/-
Simplices of the base change of the slice under a vertex.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Faces
import Canon.Lemmas.Checks.InfinityCat.StronglyInitialSlice
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.FurtherNotions.InfinityFoundations.SliceUnder

/-!
# Objects under a vertex along a map

Let `G : A ⟶ X` be a map of simplicial sets and `c` a vertex of `X`.  A simplex of the base change
of the slice `X_{c/}` along `G` is a simplex of `A` with a simplex of `X` of one dimension more,
whose first vertex is `c` and whose opposite face is the image under `G`.

* `ComparisonTheorems.TCPresentation.UnderAlong G c`: the base change.
* `ComparisonTheorems.TCPresentation.UnderAlong.leg`: the simplex of `X`.
* `ComparisonTheorems.TCPresentation.UnderAlong.exists_extension`: extension of maps from a boundary.
* `ComparisonTheorems.TCPresentation.UnderAlong.isUniversalArrow`: the leg of a strongly initial vertex is
  a universal arrow.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityFoundations InfinityCat
open FoundationalLemmas.CoCartesianSlice FurtherNotions.SliceUnder

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {A X : SSet.{u}}

/-- The base change of the slice under the vertex `c` along `G`. -/
abbrev UnderAlong (G : A ⟶ X) (c : X _⦋0⦌) : SSet.{u} :=
  pullback (sliceUnderVertexForget c) G

/-- Being a universal arrow depends only on the edge. -/
theorem isUniversalArrow_congr {G : A ⟶ X} {a a' : X _⦋0⦌} {x x' : A _⦋0⦌}
    {e : Edge a (G.app _ x)} {e' : Edge a' (G.app _ x')} (he : IsUniversalArrow G e) (ha : a = a')
    (hx : x = x') (h : e.edge = e'.edge) : IsUniversalArrow G e' := by
  subst ha hx
  obtain rfl : e = e' := Edge.ext h
  exact he

/-- The first vertex of an edge. -/
theorem map_const_zero_edge {a b : X _⦋0⦌} (e : Edge a b) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = a := by
  refine Eq.trans (congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => X.map g.op e.edge) ?_) e.src_eq
  exact SimplexCategory.Hom.ext_zero_left _ _ rfl

namespace UnderAlong

variable {G : A ⟶ X} {c : X _⦋0⦌} {n : ℕ}

/-- The simplex of `A`. -/
abbrev base (s : (UnderAlong G c) _⦋n⦌) : A _⦋n⦌ :=
  (pullback.snd (sliceUnderVertexForget c) G).app _ s

/-- The simplex of `X` with first vertex `c`. -/
abbrev leg (s : (UnderAlong G c) _⦋n⦌) : X _⦋n + 1⦌ :=
  leg₀ (n := ⦋n⦌) (SSet.const c) ((pullback.fst (sliceUnderVertexForget c) G).app _ s)

/-- The face of the leg opposite to `c` is the image of the simplex of `A`. -/
theorem δ_zero_leg (s : (UnderAlong G c) _⦋n⦌) : X.δ 0 (leg s) = G.app _ (base s) :=
  (forget_eq_δ c _).symm.trans (congrArg (fun φ : UnderAlong G c ⟶ X => φ.app _ s)
    (pullback.condition (f := sliceUnderVertexForget c) (g := G)))

/-- The other faces of the leg are the legs of the faces. -/
theorem δ_succ_leg (s : (UnderAlong G c) _⦋n + 1⦌) (i : Fin (n + 2)) :
    X.δ i.succ (leg s) = leg ((UnderAlong G c).δ i s) :=
  (leg₀_δ c i _).symm.trans (congrArg (leg₀ (n := ⦋n⦌) (SSet.const c))
    (SSet.δ_naturality_apply (pullback.fst (sliceUnderVertexForget c) G) i s).symm)

/-- The first vertex of the leg of a vertex. -/
theorem δ_one_leg (s : (UnderAlong G c) _⦋0⦌) : X.δ 1 (leg s) = c := by
  refine Eq.trans ?_ ((map_first_leg₀ (n := ⦋0⦌) (SSet.const c)
    ((pullback.fst (sliceUnderVertexForget c) G).app _ s)).trans (SSet.yonedaEquiv_const c))
  exact congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => X.map g.op (leg s))
    (SimplexCategory.Hom.ext_zero_left _ _ rfl)

/-- The first edge of a leg is the leg of the first vertex. -/
theorem firstEdge_leg (s : (UnderAlong G c) _⦋n⦌) :
    InfinityCat.firstEdge (leg s) =
      leg ((UnderAlong G c).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op s) := by
  have h := leg₀_map (n := ⦋n⦌) (SSet.const c) (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
    ((pullback.fst (sliceUnderVertexForget c) G).app _ s)
  refine Eq.trans ?_ (h.symm.trans (congrArg (leg₀ (n := ⦋0⦌) (SSet.const c))
    (NatTrans.naturality_apply (pullback.fst (sliceUnderVertexForget c) G) _ s).symm))
  refine congrArg (fun g : ⦋1⦌ ⟶ ⦋n + 1⦌ => X.map g.op (leg s)) ?_
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  fin_cases i
  · exact (extend₀_zero (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).symm
  · exact (extend₀_succ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) 0).symm

/-- Simplices with the same simplex of `A` and the same leg are equal. -/
theorem ext {s s' : (UnderAlong G c) _⦋n⦌} (h : base s = base s') (h' : leg s = leg s') :
    s = s' := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (leg₀_injective _ h')
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm h

/-- A simplex from its simplex of `A` and its leg. -/
theorem exists_eq (a : A _⦋n⦌) (T : X _⦋n + 1⦌) (h : X.δ 0 T = G.app _ a)
    (hT : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op T = c) :
    ∃ s : (UnderAlong G c) _⦋n⦌, base s = a ∧ leg s = T := by
  let η : (SSet.sliceUnderVertex c) _⦋n⦌ :=
    ofLeg₀ (n := ⦋n⦌) (SSet.const c) T (hT.trans (SSet.yonedaEquiv_const c).symm)
  have hη : leg₀ (n := ⦋n⦌) (SSet.const c) η = T := leg₀_ofLeg₀ (n := ⦋n⦌) _ T _
  have w : SSet.yonedaEquiv.symm η ≫ sliceUnderVertexForget c = SSet.yonedaEquiv.symm a ≫ G := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, forget_eq_δ, hη, h]
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ w), ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (pullback.lift_snd _ _ w)).trans (Equiv.apply_symm_apply _ _))
  · exact (congrArg (leg₀ (n := ⦋n⦌) (SSet.const c)) ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ w)).trans
        (Equiv.apply_symm_apply _ _)))).trans hη

section Boundary

variable (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ UnderAlong G c)

/-- The faces of the map to `A`. -/
theorem boundaryFace_comp_snd (i : Fin (n + 2)) :
    boundaryFace (σ ≫ pullback.snd (sliceUnderVertexForget c) G) i = base (boundaryFace σ i) :=
  (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)

/-- The legs of the faces of a map from a boundary agree. -/
theorem δ_leg_boundaryFace {a b : Fin (n + 1)} (h : a ≤ b) :
    X.δ (a.succ : Fin (n + 2)) (leg (boundaryFace σ b.succ)) =
      X.δ b.succ (leg (boundaryFace σ a.castSucc)) := by
  have key : ∀ i, leg₀ (n := ⦋n⦌) (SSet.const c) (SSet.yonedaEquiv (boundary.ι i ≫
      σ ≫ pullback.fst (sliceUnderVertexForget c) G)) = leg (boundaryFace σ i) := fun i =>
    congrArg (leg₀ (n := ⦋n⦌) (SSet.const c))
      ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _))
  rw [← key, ← key]
  exact (Checks.StronglyInitialSlice.δ_leg₀_boundary
    (σ ≫ pullback.fst (sliceUnderVertexForget c) G) a b h).symm

/-- The first edge of the leg of a face that contains the first vertex. -/
theorem firstEdge_leg_boundaryFace (i : Fin (n + 1)) :
    InfinityCat.firstEdge (leg (boundaryFace σ i.succ)) = leg (σ.app _ (boundaryVertex n 0)) := by
  refine (firstEdge_leg _).trans (congrArg leg ?_)
  rw [boundaryFace, SSet.yonedaEquiv_comp, ← NatTrans.naturality_apply]
  refine congrArg (σ.app _) (Eq.trans ?_ ((boundary_ι_app_vertex n i.succ 0).trans
    (congrArg (boundaryVertex n) (Fin.succ_succAbove_zero i))))
  exact (SSet.yonedaEquiv_naturality _ _).trans (yonedaEquiv_zero _)

/-- A map from a boundary extends if its simplices of `A` and its legs do. -/
theorem exists_extension (t : A _⦋n + 1⦌) (T : X _⦋n + 2⦌)
    (ht : ∀ i : Fin (n + 2), A.δ i t = base (boundaryFace σ i)) (h₀ : X.δ 0 T = G.app _ t)
    (hT : ∀ i : Fin (n + 2), X.δ i.succ T = leg (boundaryFace σ i)) :
    ∃ τ : Δ[n + 1] ⟶ UnderAlong G c, ∂Δ[n + 1].ι ≫ τ = σ := by
  obtain ⟨s, rfl, rfl⟩ := exists_eq (c := c) t T h₀ (by
    have e : SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 ≫ SimplexCategory.δ (Fin.succ 0 : Fin (n + 3)) =
        SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Fin.succ_succAbove_zero (0 : Fin (n + 2))))
    refine (congrArg (fun g : ⦋0⦌ ⟶ ⦋n + 2⦌ => X.map g.op T) e.symm).trans ?_
    rw [op_comp, Functor.map_comp_apply]
    exact (congrArg (X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op) (hT 0)).trans
      ((map_first_leg₀ (n := ⦋n⦌) (SSet.const c) _).trans (SSet.yonedaEquiv_const c)))
  refine ⟨_, boundary_ι_comp_eq (s := s) fun i => ext ?_ ((δ_succ_leg s i).symm.trans (hT i))⟩
  exact (SSet.δ_naturality_apply (pullback.snd (sliceUnderVertexForget c) G) i s).trans (ht i)

end Boundary

/-- A vertex whose leg is degenerate is strongly initial. -/
theorem isStronglyInitial_of_leg_eq [Quasicategory X] {s : (UnderAlong (𝟙 X) c) _⦋0⦌}
    (hs : leg s = X.σ 0 c) : IsStronglyInitial s := by
  intro n σ hσ
  let g : Fin (n + 2) → X _⦋n + 1⦌ := fun i => leg (boundaryFace σ i)
  obtain ⟨T, hT, -⟩ := (HomInitial.isCoCartesianEdge_degenerate (X := X) (z := c)
    rfl).exists_simplex (Fin.cases (g 0) g) (fun a b hab ha hb => by
      obtain ⟨a, rfl⟩ := a.eq_succ_of_ne_zero (fun h => ha (by rw [h]; rfl))
      obtain ⟨b, rfl⟩ := b.eq_succ_of_ne_zero (Fin.ne_zero_of_lt
        ((Fin.succ_pos a).trans_le hab))
      exact δ_leg_boundaryFace σ (Fin.succ_le_succ_iff.1 hab))
      (SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[n + 2] ⟶ Δ[0]))
      (fun j hj => SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
      ((firstEdge_leg_boundaryFace σ (Fin.last n)).trans ((congrArg leg hσ).trans hs))
  refine exists_extension σ (X.δ 0 T) T (fun i => ?_) rfl fun i => hT _ (Fin.succ_ne_zero i)
  exact (SSet.δ_comp_δ_apply (i := 0) (j := i) (Fin.zero_le _) T).symm.trans
    ((congrArg (X.δ 0) (hT _ (Fin.succ_ne_zero i))).trans (δ_zero_leg _))

/-- The leg of a strongly initial vertex is a universal arrow. -/
theorem isUniversalArrow [Quasicategory A] [Quasicategory X] {x : A _⦋0⦌}
    {e : Edge c (G.app _ x)} {v : (UnderAlong G c) _⦋0⦌} (hv : base v = x) (hv' : leg v = e.edge)
    (h : IsStronglyInitial v) : IsUniversalArrow G e := by
  obtain ⟨s, hs, hs'⟩ := exists_eq (G := 𝟙 X) (c := c) c (X.σ 0 c) (X.δ_comp_σ_self_apply 0 c)
    (map_const_zero_edge (.id c))
  obtain ⟨f, hf, hf'⟩ := exists_eq (G := 𝟙 X) (c := c) e.edge (X.σ 0 e.edge)
    (X.δ_comp_σ_self_apply 0 _) ((Functor.map_comp_apply _ _ _ _).symm.trans
      ((congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => X.map g.op e.edge)
        (SimplexCategory.Hom.ext_zero_left _ _ rfl)).trans (map_const_zero_edge e)))
  have hS : IsStronglyInitial ((pullback.fst (sliceUnderVertexForget c) (𝟙 X)).app _ s) :=
    (isStronglyInitial_app_iff_of_trivialFibration
      (MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u}).rlp _) s).2
        (isStronglyInitial_of_leg_eq hs')
  have hc : (sliceUnderVertexForget c).app _
      ((pullback.fst (sliceUnderVertexForget c) (𝟙 X)).app _ s) = c :=
    (forget_eq_δ c _).trans ((congrArg (X.δ 0) hs').trans (X.δ_comp_σ_self_apply 0 c))
  have key := isUniversalArrow_of_isStronglyInitial_pullback (G := G)
    (leftFibrations_sliceUnderVertexForget c) hS v
    (.mk ((pullback.fst (sliceUnderVertexForget c) (𝟙 X)).app _ f)
      (leg₀_injective (n := ⦋0⦌) _ ((leg₀_δ c 1 _).trans ((congrArg (X.δ 2) hf').trans
        (((X.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e.edge).trans
          (congrArg (X.σ 0) e.src_eq)).trans hs'.symm))))
      (leg₀_injective (n := ⦋0⦌) _ ((leg₀_δ c 0 _).trans ((congrArg (X.δ 1) hf').trans
        ((X.δ_comp_σ_succ_apply 0 e.edge).trans hv'.symm)))))
    (.mk e.edge (e.src_eq.trans hc.symm) (e.tgt_eq.trans (congrArg (G.app _) hv.symm)))
    ((forget_eq_δ c _).trans ((congrArg (X.δ 0) hf').trans
      (X.δ_comp_σ_self_apply 0 e.edge))).symm h
  exact isUniversalArrow_congr key hc hv rfl

end UnderAlong

end ComparisonTheorems.TCPresentation
