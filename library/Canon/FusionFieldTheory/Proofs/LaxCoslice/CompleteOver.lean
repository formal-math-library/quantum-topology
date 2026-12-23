import Canon.HigherCat.DwyerKan.Witnesses.FullyFaithfulComplete
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.InvertibleTriangle
import Canon.Lemmas.HigherCat.SegalInverse

/-!
# Completeness over a complete Segal space

Let `p : L ⟶ T` be a map from a Segal space to a complete one.  If the part of `L` over the
identity arrows of `T`, the homotopy fibre product of `p` with the degeneracies of `T`, is
complete, then so is `L`: an invertible arrow of `L` lies over one of `T`, hence up to a path
over an identity, and it is invertible there because the triangles that invert it also lie over
degenerate ones.

## Main definitions

* `FusionFieldTheory.identityCells T`: the degeneracies of `T` from its objects.

## Main results

* `FusionFieldTheory.exists_identityCells_π₀_mk_eq`: a triangle of invertible arrows of a
  complete Segal space is a degenerate one up to a path.
* `FusionFieldTheory.isCompleteSegalSpace_of_overIdentities`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

open HigherCat

namespace FusionFieldTheory

variable {L T : SimplicialObject SSet.{u}}

/-- The degeneracies of a simplicial space from its level `0`, as a map from the constant one. -/
def identityCells (T : SimplicialObject SSet.{u}) :
    (Functor.const SimplexCategoryᵒᵖ).obj (T _⦋0⦌) ⟶ T where
  app j := T.map (SimplexCategory.isTerminalZero.from j.unop).op
  naturality i j φ := by
    have h : SimplexCategory.isTerminalZero.from j.unop =
        φ.unop ≫ SimplexCategory.isTerminalZero.from i.unop :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    change 𝟙 _ ≫ T.map _ = T.map _ ≫ T.map φ
    rw [Category.id_comp, h, op_comp, Functor.map_comp, Quiver.Hom.op_unop]

/-- At level `0` the degeneracies are the identity. -/
theorem identityCells_app_zero (T : SimplicialObject SSet.{u}) :
    (identityCells T).app (op ⦋0⦌) = 𝟙 _ := by
  change T.map (SimplexCategory.isTerminalZero.from ⦋0⦌).op = 𝟙 _
  rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.isTerminalZero.from ⦋0⦌) (𝟙 _),
    op_id, T.map_id]

/-- At level `1` the degeneracies are the identity arrows. -/
theorem identityCells_app_one (T : SimplicialObject SSet.{u}) :
    (identityCells T).app (op ⦋1⦌) = T.σ 0 :=
  congrArg (fun f => T.map (Quiver.Hom.op f)) (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The projection of a homotopy fibre product along a weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_hoPullback_fst_of_right {X Y Z : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] (f : X ⟶ Z) {g : Y ⟶ Z} (hg : IsWeakEquivalence g) :
    IsWeakEquivalence (hoPullback.fst f g) := by
  have hM : IsWeakEquivalence (hoPullback.map (f := f) (g := g) (f' := f) (g' := 𝟙 Z) (𝟙 X) g
      (𝟙 Z) (by simp) (by simp)) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id X) hg
      (isWeakEquivalence_id Z) _ _
  have hp : IsWeakEquivalence (hoPullback.fst f (𝟙 Z)) :=
    (isWeakEquivalence_hoPullback_lift_id f).of_comp_left
      ((congrArg IsWeakEquivalence (hoPullback.lift_fst (a := 𝟙 X) (b := f) (f := f) (g := 𝟙 Z)
        (by simp))).mpr (isWeakEquivalence_id X))
  have e : hoPullback.map (f := f) (g := g) (f' := f) (g' := 𝟙 Z) (𝟙 X) g (𝟙 Z) (by simp)
      (by simp) ≫ hoPullback.fst f (𝟙 Z) = hoPullback.fst f g := by
    rw [hoPullback.map_fst, Category.comp_id]
  exact e ▸ hM.comp hp

/-- The path components of two invertible arrows in the space of invertible arrows agree when
those in the space of arrows do. -/
theorem π₀_mk_invSpace_eq (hL : ∀ m : ℕ, SSet.KanComplex (L _⦋m⦌))
    {a b : (invSpace L : SSet.{u}) _⦋0⦌} (h : SSet.π₀.mk a.1 = SSet.π₀.mk b.1) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  have := hL 1
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  have hmem : e.edge ∈ (invSpace L).obj (op ⦋1⦌) := by
    intro i
    fin_cases i
    · have : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
        ext j; fin_cases j; rfl
      change IsInvertible L ((L _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge)
      rw [this]
      exact e.src_eq.symm ▸ isInvertible_of_mem_invSpace a.2
    · have : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
        ext j; fin_cases j; rfl
      change IsInvertible L ((L _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge)
      rw [this]
      exact e.tgt_eq.symm ▸ isInvertible_of_mem_invSpace b.2
  exact SSet.π₀.sound (SSet.Edge.mk (⟨e.edge, hmem⟩ : (invSpace L : SSet.{u}) _⦋1⦌)
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))

/-- In a complete Segal space a triangle whose first two sides are invertible is, up to a path,
degenerate on an object. -/
theorem exists_identityCells_π₀_mk_eq (hT : IsCompleteSegalSpace T) (t : (T _⦋2⦌) _⦋0⦌)
    (h₂ : IsInvertible T ((T.δ 2).app (op ⦋0⦌) t))
    (h₀ : IsInvertible T ((T.δ 0).app (op ⦋0⦌) t)) :
    ∃ z : (T _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk t = SSet.π₀.mk (((identityCells T).app (op ⦋2⦌)).app (op ⦋0⦌) z) := by
  have := hT.1.1 0
  have := hT.1.1 1
  have : SSet.KanComplex (T _⦋2⦌) := hT.1.1 2
  have := kanComplex_invSpace hT.1.1
  have hS := (hT.1.2 1 1).isWeakEquivalence_lift
  have ea : SimplexCategory.subinterval (n := 2) 0 1 (by omega) = SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  have eb : SimplexCategory.subinterval (n := 2) 1 1 le_rfl = SimplexCategory.δ 0 := by
    ext i; fin_cases i <;> rfl
  let f : T _⦋1⦌ ⟶ T _⦋0⦌ := T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op
  let g : T _⦋1⦌ ⟶ T _⦋0⦌ := T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  have hv : ∀ i : Fin 2, toInvSpace T ≫ (invSpace T).ι ≫
      T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op = 𝟙 _ := fun i => by
    have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [toInvSpace_ι_assoc, SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h, op_id, T.map_id]
  let M : hoPullback (𝟙 (T _⦋0⦌)) (𝟙 (T _⦋0⦌)) ⟶
      hoPullback ((invSpace T).ι ≫ f) ((invSpace T).ι ≫ g) :=
    hoPullback.map (toInvSpace T) (toInvSpace T) (𝟙 _) (by simpa [f] using (hv 1).symm)
      (by simpa [g] using (hv 0).symm)
  have hM : IsWeakEquivalence M :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hT.2 hT.2 (isWeakEquivalence_id _) _ _
  let N : hoPullback ((invSpace T).ι ≫ f) ((invSpace T).ι ≫ g) ⟶ hoPullback f g :=
    hoPullback.map (invSpace T).ι (invSpace T).ι (𝟙 _) (by simp) (by simp)
  have mem : ∀ e : (T _⦋1⦌) _⦋0⦌, IsInvertible T e → e ∈ (invSpace T).obj (op ⦋0⦌) :=
    fun e he i => by
      have : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := Subsingleton.elim _ _
      simpa [this] using he
  let a : Δ[0] ⟶ (invSpace T : SSet.{u}) := SSet.const ⟨_, mem _ h₂⟩
  let b : Δ[0] ⟶ (invSpace T : SSet.{u}) := SSet.const ⟨_, mem _ h₀⟩
  have ha : a ≫ (invSpace T).ι = SSet.const t ≫ T.δ 2 :=
    Eq.trans (SSet.const_comp _ _) (SSet.const_comp t (T.δ 2)).symm
  have hb : b ≫ (invSpace T).ι = SSet.const t ≫ T.δ 0 :=
    Eq.trans (SSet.const_comp _ _) (SSet.const_comp t (T.δ 0)).symm
  have w : a ≫ (invSpace T).ι ≫ f = b ≫ (invSpace T).ι ≫ g := by
    have := (hT.1.2 1 1).w
    rw [ea, eb] at this
    rw [reassoc_of% ha, reassoc_of% hb]
    exact congrArg (SSet.const t ≫ ·) this
  let v := hoPullback.lift w
  let x₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  obtain ⟨c, hc⟩ := ((isWeakEquivalence_hoPullback_lift_id (𝟙 (T _⦋0⦌))).comp hM).bijective_mapπ₀.2
    (SSet.π₀.mk (v.app (op ⦋0⦌) x₀))
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨z, hS.bijective_mapπ₀.1 ?_⟩
  have hd := congrArg (SSet.mapπ₀ N) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hd
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  have e₁ : v ≫ N = SSet.const t ≫ hoPullback.lift (hT.1.2 1 1).w := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (ha.trans (congrArg (fun h => _ ≫ T.map (Quiver.Hom.op h))
        ea.symm))
      (hb.trans (congrArg (fun h => _ ≫ T.map (Quiver.Hom.op h)) eb.symm))
  have e₂ : (hoPullback.lift (a := 𝟙 (T _⦋0⦌)) (b := 𝟙 (T _⦋0⦌)) (f := 𝟙 (T _⦋0⦌))
        (g := 𝟙 (T _⦋0⦌)) (by simp) ≫ M) ≫ N =
      (identityCells T).app (op ⦋2⦌) ≫ hoPullback.lift (hT.1.2 1 1).w := by
    rw [hoPullback.lift_map, hoPullback.lift_map, hoPullback.comp_lift]
    refine hoPullback.lift_congr _ ?_ ?_ <;>
    · rw [Category.id_comp, toInvSpace_ι]
      exact (congrArg (fun h => T.map (Quiver.Hom.op h))
        (SimplexCategory.isTerminalZero.hom_ext _ _)).trans (T.map_comp _ _)
  refine (Eq.trans ?_ hd.symm).trans (congrArg SSet.π₀.mk
    (congrArg (fun h => h.app (op ⦋0⦌) z) e₂))
  refine congrArg SSet.π₀.mk ?_
  refine Eq.trans ?_ (congrArg (fun h => h.app (op ⦋0⦌) x₀) e₁).symm
  exact ((congrArg (fun h : Δ[0] ⟶ _ => h.app (op ⦋0⦌) x₀)
    (SSet.const_comp t (hoPullback.lift (hT.1.2 1 1).w))).trans (const_app_vertex _ _)).symm

/-- The arrow underlying the point of a space of arrows given by an arrow. -/
theorem fst_ofEdge (e : (L _⦋1⦌) _⦋0⦌) :
    (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.ofEdge L e) = e :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))

/-- The arrow underlying the identity point of a space of arrows. -/
theorem fst_idPoint (x : (L _⦋0⦌) _⦋0⦌) :
    (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.idPoint L x) = (L.σ 0).app (op ⦋0⦌) x :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))

/-- The arrow underlying the first side of a point of a space of triangles. -/
theorem fst_first {x y z : (L _⦋0⦌) _⦋0⦌} (τ : (compSpace L x y z) _⦋0⦌) :
    (hoPullback.fst _ _).app (op ⦋0⦌) ((compSpace.first L x y z).app (op ⦋0⦌) τ) =
      (L.δ 2).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) τ) :=
  congrArg (fun f : compSpace L x y z ⟶ L _⦋1⦌ => f.app (op ⦋0⦌) τ) (hoPullback.map_fst _ _ _ _ _)

/-- The arrow underlying the last side of a point of a space of triangles. -/
theorem fst_last {x y z : (L _⦋0⦌) _⦋0⦌} (τ : (compSpace L x y z) _⦋0⦌) :
    (hoPullback.fst _ _).app (op ⦋0⦌) ((compSpace.second L x y z).app (op ⦋0⦌) τ) =
      (L.δ 0).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) τ) :=
  congrArg (fun f : compSpace L x y z ⟶ L _⦋1⦌ => f.app (op ⦋0⦌) τ) (hoPullback.map_fst _ _ _ _ _)

/-- The arrow underlying the long side of a point of a space of triangles. -/
theorem fst_long {x y z : (L _⦋0⦌) _⦋0⦌} (τ : (compSpace L x y z) _⦋0⦌) :
    (hoPullback.fst _ _).app (op ⦋0⦌) ((compSpace.composite L x y z).app (op ⦋0⦌) τ) =
      (L.δ 1).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) τ) :=
  congrArg (fun f : compSpace L x y z ⟶ L _⦋1⦌ => f.app (op ⦋0⦌) τ) (hoPullback.map_fst _ _ _ _ _)

/-- An invertible arrow is, up to a path, the first side of a triangle with degenerate long
side and the last side of another one. -/
theorem exists_triangles_of_isInvertible {e : (L _⦋1⦌) _⦋0⦌} (he : IsInvertible L e) :
    (∃ t : (L _⦋2⦌) _⦋0⦌, SSet.π₀.mk ((L.δ 2).app (op ⦋0⦌) t) = SSet.π₀.mk e ∧
      SSet.π₀.mk ((L.δ 1).app (op ⦋0⦌) t) =
        SSet.π₀.mk ((L.σ 0).app (op ⦋0⦌) (edgeSource L e))) ∧
    ∃ t : (L _⦋2⦌) _⦋0⦌, SSet.π₀.mk ((L.δ 0).app (op ⦋0⦌) t) = SSet.π₀.mk e ∧
      SSet.π₀.mk ((L.δ 1).app (op ⦋0⦌) t) =
        SSet.π₀.mk ((L.σ 0).app (op ⦋0⦌) (edgeTarget L e)) := by
  obtain ⟨⟨_, τ, h₂, -, h₁⟩, _, τ', -, h₀', h₁'⟩ := he
  refine ⟨⟨(hoPullback.fst _ _).app (op ⦋0⦌) τ, ?_, ?_⟩,
    (hoPullback.fst _ _).app (op ⦋0⦌) τ', ?_, ?_⟩
  · exact (congrArg SSet.π₀.mk (fst_first τ)).symm.trans ((congrArg
      (SSet.mapπ₀ (hoPullback.fst _ _)) h₂).trans (congrArg SSet.π₀.mk (fst_ofEdge e)))
  · exact (congrArg SSet.π₀.mk (fst_long τ)).symm.trans ((congrArg
      (SSet.mapπ₀ (hoPullback.fst _ _)) h₁).trans (congrArg SSet.π₀.mk (fst_idPoint _)))
  · exact (congrArg SSet.π₀.mk (fst_last τ')).symm.trans ((congrArg
      (SSet.mapπ₀ (hoPullback.fst _ _)) h₀').trans (congrArg SSet.π₀.mk (fst_ofEdge e)))
  · exact (congrArg SSet.π₀.mk (fst_long τ')).symm.trans ((congrArg
      (SSet.mapπ₀ (hoPullback.fst _ _)) h₁').trans (congrArg SSet.π₀.mk (fst_idPoint _)))

/-- In a Segal space, if the second short side and the long side of a triangle are invertible,
so is the first short side. -/
theorem isInvertible_δ_two_of_triangle (hL : IsSegalSpace L) (t : (L _⦋2⦌) _⦋0⦌)
    (h₀ : IsInvertible L ((L.δ 0).app (op ⦋0⦌) t))
    (h₁ : IsInvertible L ((L.δ 1).app (op ⦋0⦌) t)) :
    IsInvertible L ((L.δ 2).app (op ⦋0⦌) t) := by
  have := (SegalPoint.isIso_arrowOf_iff hL (x := ⟨triangleVertex L t 1⟩)
    (y := ⟨triangleVertex L t 2⟩) _ (edgeSource_δ L t 0) (edgeTarget_δ L t 0)).2 h₀
  have h₁' := (SegalPoint.isIso_arrowOf_iff hL (x := ⟨triangleVertex L t 0⟩)
    (y := ⟨triangleVertex L t 2⟩) _ (edgeSource_δ L t 1) (edgeTarget_δ L t 1)).2 h₁
  rw [← SegalPoint.arrowOf_comp hL t] at h₁'
  exact (SegalPoint.isIso_arrowOf_iff hL (x := ⟨triangleVertex L t 0⟩)
    (y := ⟨triangleVertex L t 1⟩) _ (edgeSource_δ L t 2) (edgeTarget_δ L t 2)).1
      (IsIso.of_isIso_comp_right _ (SegalPoint.arrowOf hL (x := ⟨triangleVertex L t 1⟩)
        (y := ⟨triangleVertex L t 2⟩) ((L.δ 0).app (op ⦋0⦌) t) (edgeSource_δ L t 0)
        (edgeTarget_δ L t 0)))

/-- Over a family of invertible arrows of a complete Segal space, the homotopy fibre product with
the degeneracy from the objects is weakly equivalent to the family. -/
theorem isWeakEquivalence_hoPullback_fst_σ (hT : IsCompleteSegalSpace T) {S : SSet.{u}}
    [SSet.KanComplex S] (f : S ⟶ T _⦋1⦌) (hf : ∀ s, IsInvertible T (f.app (op ⦋0⦌) s)) :
    IsWeakEquivalence (hoPullback.fst f (T.σ 0)) := by
  have := hT.1.1 0
  have := kanComplex_invSpace hT.1.1
  have hr : SSet.Subcomplex.range f ≤ invSpace T := range_le_invSpace f hf
  obtain ⟨f', rfl⟩ : ∃ f' : S ⟶ (invSpace T : SSet.{u}), f' ≫ (invSpace T).ι = f :=
    ⟨SSet.Subcomplex.lift _ hr, SSet.Subcomplex.lift_ι _ _⟩
  obtain ⟨P, hP⟩ := exists_comp_map_invSpace_ι_eq (X := T)
    (hoPullback.path (f' ≫ (invSpace T).ι) (T.σ 0)) (Fin.forall_fin_two.2 ⟨fun k => by
      have e := congrArg (fun ψ : hoPullback (f' ≫ (invSpace T).ι) (T.σ 0) ⟶ T _⦋1⦌ =>
        ψ.app (op ⦋0⦌) k) (hoPullback.condition₀ (f' ≫ (invSpace T).ι) (T.σ 0))
      exact (congrArg (IsInvertible T) e).mp (hf _), fun k => by
      have e := congrArg (fun ψ : hoPullback (f' ≫ (invSpace T).ι) (T.σ 0) ⟶ T _⦋1⦌ =>
        ψ.app (op ⦋0⦌) k) (hoPullback.condition₁ (f' ≫ (invSpace T).ι) (T.σ 0))
      exact (congrArg (IsInvertible T) e).mp (isInvertible_degenerate T _)⟩)
  let M : hoPullback f' (toInvSpace T) ⟶ hoPullback (f' ≫ (invSpace T).ι) (T.σ 0) :=
    hoPullback.map (𝟙 _) (𝟙 _) (invSpace T).ι (by simp) (by simp [toInvSpace_ι])
  have h₀ : hoPullback.fst (f' ≫ (invSpace T).ι) (T.σ 0) ≫ f' = P ≫ pathSpace.ev _ 0 := by
    rw [← cancel_mono (invSpace T).ι, Category.assoc, hoPullback.condition₀, ← hP,
      Category.assoc, Category.assoc, pathSpace.map_ev]
  have h₁ : hoPullback.snd (f' ≫ (invSpace T).ι) (T.σ 0) ≫ toInvSpace T =
      P ≫ pathSpace.ev _ 1 := by
    rw [← cancel_mono (invSpace T).ι, Category.assoc, toInvSpace_ι, hoPullback.condition₁, ← hP,
      Category.assoc, Category.assoc, pathSpace.map_ev]
  have hM : IsIso M := by
    have : Mono ((ihom Δ[1]).map (invSpace T).ι) := inferInstance
    refine ⟨hoPullback.mk _ _ P h₀ h₁, ?_, ?_⟩
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [M]
      · simp [M]
      · rw [← cancel_mono ((ihom Δ[1]).map (invSpace T).ι)]
        simp [M, hP]
    · refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [M, hP]
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso M) ?_
  rw [hoPullback.map_fst, Category.comp_id]
  exact isWeakEquivalence_hoPullback_fst_of_right f' hT.2

/-- A Segal space over a complete one is complete if its part over the identity arrows is. -/
theorem isCompleteSegalSpace_of_overIdentities (p : L ⟶ T) (hL : IsSegalSpace L)
    (hT : IsCompleteSegalSpace T)
    (h : IsCompleteSegalSpace (hoPullbackFunctor p (identityCells T))) :
    IsCompleteSegalSpace L := by
  have := hL.1 0
  have := hL.1 1
  have := hT.1.1 0
  have := hT.1.1 1
  have := kanComplex_invSpace hL.1
  let W := hoPullbackFunctor p (identityCells T)
  let q : W ⟶ L := hoPullbackFunctor.fst p (identityCells T)
  have : SSet.KanComplex (((Functor.const SimplexCategoryᵒᵖ).obj (T _⦋0⦌)).obj (op ⦋0⦌)) :=
    hT.1.1 0
  have hq₀ : IsWeakEquivalence (q.app (op ⦋0⦌)) :=
    isWeakEquivalence_hoPullback_fst_of_right _
      (by rw [identityCells_app_zero]; exact isWeakEquivalence_id _)
  -- invertible arrows and their lifts
  let c₁ : T _⦋0⦌ ⟶ T _⦋1⦌ := (identityCells T).app (op ⦋1⦌)
  let J := hoPullback ((invSpace L).ι ≫ p.app (op ⦋1⦌)) c₁
  let jfst : J ⟶ (invSpace L : SSet.{u}) := hoPullback.fst _ _
  let jmap : J ⟶ W.obj (op ⦋1⦌) :=
    hoPullback.map (f' := p.app (op ⦋1⦌)) (g' := c₁) (invSpace L).ι (𝟙 _) (𝟙 _) (by simp)
      (by simp)
  have hJ : IsWeakEquivalence jfst := by
    have key : ∀ (g : T _⦋0⦌ ⟶ T _⦋1⦌), g = T.σ 0 →
        IsWeakEquivalence (hoPullback.fst ((invSpace L).ι ≫ p.app (op ⦋1⦌)) g) := by
      rintro g rfl
      exact isWeakEquivalence_hoPullback_fst_σ hT _
        fun s => (isInvertible_of_mem_invSpace s.2).map p
    exact key c₁ (identityCells_app_one T)
  have sq : IsPullback jmap jfst (q.app (op ⦋1⦌)) (invSpace L).ι := by
    exact isPullback_hoPullback_map_fst (invSpace L).ι (p.app (op ⦋1⦌)) c₁
  have inj : ∀ w w' : (W.obj (op ⦋1⦌)) _⦋0⦌,
      IsInvertible L ((q.app (op ⦋1⦌)).app (op ⦋0⦌) w) →
      SSet.π₀.mk ((q.app (op ⦋1⦌)).app (op ⦋0⦌) w) =
        SSet.π₀.mk ((q.app (op ⦋1⦌)).app (op ⦋0⦌) w') →
      SSet.π₀.mk w = SSet.π₀.mk w' := by
    have lift : ∀ w : (W.obj (op ⦋1⦌)) _⦋0⦌,
        IsInvertible L ((q.app (op ⦋1⦌)).app (op ⦋0⦌) w) →
        ∃ j : J _⦋0⦌, jmap.app (op ⦋0⦌) j = w ∧
          (jfst.app (op ⦋0⦌) j).1 = (q.app (op ⦋1⦌)).app (op ⦋0⦌) w := by
      intro w hw
      have hmem : (q.app (op ⦋1⦌)).app (op ⦋0⦌) w ∈ (invSpace L).obj (op ⦋0⦌) := fun i => by
        have : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := Subsingleton.elim _ _
        simpa [this] using hw
      obtain ⟨j, hj₁, hj₂⟩ := Types.exists_of_isPullback
        (sq.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))) w ⟨_, hmem⟩ rfl
      exact ⟨j, hj₁, congrArg Subtype.val hj₂⟩
    intro w w' hw e
    obtain ⟨j, rfl, hj⟩ := lift w hw
    obtain ⟨j', rfl, hj'⟩ := lift w' ((isInvertible_congr_of_π₀_mk_eq hL.1 e).1 hw)
    rw [← hj, ← hj'] at e
    have := hJ.bijective_mapπ₀.1 (a₁ := SSet.π₀.mk j) (a₂ := SSet.π₀.mk j')
      (π₀_mk_invSpace_eq hL.1 e)
    exact congrArg (SSet.mapπ₀ jmap) this
  have nat : ∀ (i : Fin 3) (s : (W.obj (op ⦋2⦌)) _⦋0⦌),
      (q.app (op ⦋1⦌)).app (op ⦋0⦌) ((W.map (SimplexCategory.δ i).op).app (op ⦋0⦌) s) =
        (L.δ i).app (op ⦋0⦌) ((q.app (op ⦋2⦌)).app (op ⦋0⦌) s) := fun i s =>
    congrArg (fun f : W.obj (op ⦋2⦌) ⟶ L.obj (op ⦋1⦌) => f.app (op ⦋0⦌) s)
      (q.naturality (SimplexCategory.δ i).op)
  have natp : ∀ (i : Fin 3) (t : (L _⦋2⦌) _⦋0⦌),
      (T.δ i).app (op ⦋0⦌) ((p.app (op ⦋2⦌)).app (op ⦋0⦌) t) =
        (p.app (op ⦋1⦌)).app (op ⦋0⦌) ((L.δ i).app (op ⦋0⦌) t) := fun i t =>
    (congrArg (fun f : L.obj (op ⦋2⦌) ⟶ T.obj (op ⦋1⦌) => f.app (op ⦋0⦌) t)
      (p.naturality (SimplexCategory.δ i).op)).symm
  -- a triangle of invertible arrows with degenerate long side lifts
  have liftTriangle : ∀ (x : (L _⦋0⦌) _⦋0⦌) (t : (L _⦋2⦌) _⦋0⦌),
      SSet.π₀.mk ((L.δ 1).app (op ⦋0⦌) t) = SSet.π₀.mk ((L.σ 0).app (op ⦋0⦌) x) →
      IsInvertible L ((L.δ 2).app (op ⦋0⦌) t) → IsInvertible L ((L.δ 0).app (op ⦋0⦌) t) →
      ∃ s : (W.obj (op ⦋2⦌)) _⦋0⦌, (q.app (op ⦋2⦌)).app (op ⦋0⦌) s = t ∧
        IsInvertible W ((W.map (SimplexCategory.δ 1).op).app (op ⦋0⦌) s) := by
    intro x t e h₂ h₀
    obtain ⟨z, hz⟩ := exists_identityCells_π₀_mk_eq hT ((p.app (op ⦋2⦌)).app (op ⦋0⦌) t)
      ((congrArg (IsInvertible T) (natp 2 t)).mpr (h₂.map p))
      ((congrArg (IsInvertible T) (natp 0 t)).mpr (h₀.map p))
    have : SSet.KanComplex (T.obj (op ⦋2⦌)) := hT.1.1 2
    obtain ⟨s, hs⟩ : ∃ s : (W.obj (op ⦋2⦌)) _⦋0⦌, (q.app (op ⦋2⦌)).app (op ⦋0⦌) s = t :=
      (hoPullback.exists_app_fst_eq_of_π₀_mk_eq (p.app (op ⦋2⦌))
        ((identityCells T).app (op ⦋2⦌)) t z hz).imp fun _ h => h.1
    refine ⟨s, hs, ?_⟩
    obtain ⟨c, hc⟩ := hq₀.bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    have hnat := congrArg (fun f : W.obj (op ⦋0⦌) ⟶ L.obj (op ⦋1⦌) => f.app (op ⦋0⦌) y)
      (q.naturality (SimplexCategory.σ 0).op)
    have hy : SSet.π₀.mk ((L.σ 0).app (op ⦋0⦌) ((q.app (op ⦋0⦌)).app (op ⦋0⦌) y)) =
        SSet.π₀.mk ((L.σ 0).app (op ⦋0⦌) x) := congrArg (SSet.mapπ₀ (L.σ 0)) hc
    have e' : SSet.π₀.mk ((W.map (SimplexCategory.δ 1).op).app (op ⦋0⦌) s) =
        SSet.π₀.mk ((W.map (SimplexCategory.σ 0).op).app (op ⦋0⦌) y) := by
      refine inj _ _ ?_ ?_
      · rw [nat, hs]
        exact (isInvertible_congr_of_π₀_mk_eq hL.1 e).2 (isInvertible_degenerate L x)
      · rw [nat, hs, e]
        exact hy.symm.trans (congrArg SSet.π₀.mk hnat).symm
    exact (isInvertible_congr_of_π₀_mk_eq h.1.1 e').2 (isInvertible_degenerate W y)
  have refl : ∀ w : (W.obj (op ⦋1⦌)) _⦋0⦌,
      IsInvertible L ((q.app (op ⦋1⦌)).app (op ⦋0⦌) w) ↔ IsInvertible W w := by
    refine fun w => ⟨fun hw => ?_, fun hw => hw.map q⟩
    obtain ⟨⟨t, ht₂, ht₁⟩, t', ht₀', ht₁'⟩ := exists_triangles_of_isInvertible hw
    have i₂ := (isInvertible_congr_of_π₀_mk_eq hL.1 ht₂).2 hw
    have i₀' := (isInvertible_congr_of_π₀_mk_eq hL.1 ht₀').2 hw
    have i₁ := (isInvertible_congr_of_π₀_mk_eq hL.1 ht₁).2 (isInvertible_degenerate L _)
    have i₁' := (isInvertible_congr_of_π₀_mk_eq hL.1 ht₁').2 (isInvertible_degenerate L _)
    obtain ⟨s, rfl, hs⟩ :=
      liftTriangle _ t ht₁ i₂ (isInvertible_δ_zero_of_triangle hL t i₂ i₁)
    obtain ⟨s', rfl, hs'⟩ :=
      liftTriangle _ t' ht₁' (isInvertible_δ_two_of_triangle hL t' i₀' i₁') i₀'
    rw [← nat] at ht₂ i₂ ht₀' i₀'
    have e := inj _ w i₂ ht₂
    exact (isInvertible_congr_of_π₀_mk_eq h.1.1 e).1 (isInvertible_of_triangles h.1 s s' hs hs'
      (e.trans (inj _ w i₀' ht₀').symm))
  -- completeness
  obtain ⟨ψ, hψ⟩ := exists_isPullback_invSpace q refl
  have hψw : IsWeakEquivalence ψ := by
    rw [← IsPullback.isoIsPullback_hom_snd _ _ hψ.flip sq]
    exact (isWeakEquivalence_of_isIso _).comp hJ
  refine ⟨hL, hq₀.of_comp_left ?_⟩
  have e : toInvSpace W ≫ ψ = q.app (op ⦋0⦌) ≫ toInvSpace L := by
    rw [← cancel_mono (invSpace L).ι, Category.assoc, hψ.w, ← Category.assoc, toInvSpace_ι,
      Category.assoc, toInvSpace_ι]
    exact q.naturality (SimplexCategory.σ 0).op
  exact e ▸ h.2.comp hψw

end FusionFieldTheory
