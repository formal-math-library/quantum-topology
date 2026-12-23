import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PairingLift
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Kan.RightFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd

/-!
# Lifting invertible homotopies

Against an inner fibration which lifts horns of index `0` whose first edge is an equivalence,
pointwise invertible homotopies lift forwards, relative to a subcomplex with all vertices. So a
map homotopic to one that extends, through such a homotopy over a given one, extends itself.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

universe u

namespace SSet

variable {S S' B C D : SSet.{u}}

/-- The inclusion at an end of the interval. -/
noncomputable abbrev atTime (t : Fin 2) (C : SSet.{u}) : C ⟶ Δ[1] ⊗ C :=
  lift (const (stdSimplex.obj₀Equiv.symm t)) (𝟙 C)

/-- The edge traced by a point under a map out of a cylinder. -/
def cylinderEdge (h : Δ[1] ⊗ C ⟶ S) (c : C _⦋0⦌) : S _⦋1⦌ :=
  h.app _ (stdSimplex.objEquiv.symm (𝟙 _), C.σ 0 c)

/-- A map out of a cylinder is pointwise invertible if the edges traced by points are
equivalences. -/
def IsPointwiseInvertible (h : Δ[1] ⊗ C ⟶ S) : Prop :=
  ∀ c, IsEquivalenceEdge_o (Edge.mk' (cylinderEdge h c))

theorem cylinderEdge_whiskerLeft (g : C ⟶ D) (h : Δ[1] ⊗ D ⟶ S) (c : C _⦋0⦌) :
    cylinderEdge ((Δ[1] : SSet.{u}) ◁ g ≫ h) c = cylinderEdge h (g.app _ c) := by
  refine congrArg (h.app _) (Prod.ext rfl ?_)
  exact NatTrans.naturality_apply g _ c

theorem IsPointwiseInvertible.whiskerLeft {h : Δ[1] ⊗ D ⟶ S} (hh : IsPointwiseInvertible h)
    (g : C ⟶ D) : IsPointwiseInvertible ((Δ[1] : SSet.{u}) ◁ g ≫ h) := fun c ↦ by
  rw [cylinderEdge_whiskerLeft]
  exact hh _

/-- Degenerate edges are equivalences. -/
theorem isEquivalenceEdge_σ (x : S _⦋0⦌) : IsEquivalenceEdge_o (Edge.mk' (S.σ 0 x)) :=
  isEquivalenceEdge_of_edge_eq (e := Edge.id x) rfl
    ⟨{ inv := Edge.id x
       homInvId := Edge.CompStruct.idCompId x
       invHomId := Edge.CompStruct.idCompId x }⟩

/-- The simplices of maps out of the interval all whose points are equivalences. -/
def invertibleArrows (S : SSet.{u}) : ((ihom (Δ[1] : SSet.{u})).obj S).Subcomplex where
  obj n := {s | IsPointwiseInvertible (uncurry (yonedaEquiv.symm s))}
  map {n m} g s hs := by
    have e : yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj S).map g s) =
        stdSimplex.map g.unop ≫ yonedaEquiv.symm s :=
      (yonedaEquiv_symm_naturality_left g.unop s).symm
    show IsPointwiseInvertible _
    rw [e, uncurry_natural_left]
    exact IsPointwiseInvertible.whiskerLeft hs _

theorem range_le_invertibleArrows_iff (u : C ⟶ (ihom (Δ[1] : SSet.{u})).obj S) :
    Subcomplex.range u ≤ invertibleArrows S ↔ IsPointwiseInvertible (uncurry u) := by
  constructor
  · intro h c
    have h' : IsPointwiseInvertible (uncurry (yonedaEquiv.symm (u.app _ c))) := h _ ⟨c, rfl⟩
    rw [← yonedaEquiv_symm_comp, uncurry_natural_left] at h'
    have := h' (stdSimplex.obj₀Equiv.symm 0)
    rwa [cylinderEdge_whiskerLeft, show (yonedaEquiv.symm c).app _
      (stdSimplex.obj₀Equiv.symm 0) = c by rw [yonedaEquiv_symm_zero]; simp] at this
  · rintro h m _ ⟨a, rfl⟩
    show IsPointwiseInvertible _
    rw [← yonedaEquiv_symm_comp, uncurry_natural_left]
    exact h.whiskerLeft _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The indices of the pairing of a pairing core are those of the core. -/
theorem Subcomplex.PairingCore.pairing_index {A : B.Subcomplex} (h : A.PairingCore) [h.IsProper]
    (s : h.ι) :
    ((h.pairing.isUniquelyCodimOneFace (h.equivII s)).index rfl : ℕ) = h.index s := by
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- In the pairing of the cylinder on a simplex, the first edge of a horn of index `0` is traced by
a vertex. -/
theorem exists_eq_traced_edge {n : ℕ}
    (x : (prodStdSimplex.pairingCore.{u} (0 : Fin 1) n).pairing.II)
    (hx : ((prodStdSimplex.pairingCore.{u} (0 : Fin 1) n).pairing.isUniquelyCodimOneFace x).index
      rfl = 0) (g : (⦋1⦌ : SimplexCategory) ⟶ ⦋x.1.dim + 1⦌) (h₀ : (g.toOrderHom 0 : ℕ) = 0)
    (h₁ : (g.toOrderHom 1 : ℕ) = 1) :
    ∃ c : (Δ[n] : SSet.{u}) _⦋0⦌, ((Δ[1] : SSet.{u}) ⊗ (Δ[n] : SSet.{u})).map g.op
      (((prodStdSimplex.pairingCore.{u} (0 : Fin 1) n).pairing.p x).1.cast
        ((prodStdSimplex.pairingCore.{u} (0 : Fin 1) n).pairing.isUniquelyCodimOneFace x).dim_eq).simplex
          = (stdSimplex.objEquiv.symm (𝟙 _), (Δ[n] : SSet.{u}).σ 0 c) := by
  let P := prodStdSimplex.pairingCore.{u} (0 : Fin 1) n
  obtain ⟨s, rfl⟩ := P.equivII.surjective x
  have hidx : s.index = 0 :=
    Fin.ext ((P.pairing_index s).symm.trans (congrArg Fin.val hx))
  have key : ∀ (y : (Subcomplex.unionProd (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) ∂Δ[n]).N),
      y = P.type₁ s → ∀ (d : ℕ) (hd : y.dim = d + 1) (g : (⦋1⦌ : SimplexCategory) ⟶ ⦋d + 1⦌),
      (g.toOrderHom 0 : ℕ) = 0 → (g.toOrderHom 1 : ℕ) = 1 →
        ∃ c : (Δ[n] : SSet.{u}) _⦋0⦌, ((Δ[1] : SSet.{u}) ⊗ (Δ[n] : SSet.{u})).map g.op
          (y.cast hd).simplex = (stdSimplex.objEquiv.symm (𝟙 _), (Δ[n] : SSet.{u}).σ 0 c) := by
    rintro y rfl d hd g h₀ h₁
    obtain rfl : d = s.d := Nat.succ_injective hd.symm
    have e₀ : g.toOrderHom 0 = s.index.castSucc := Fin.ext (h₀.trans (by simp [hidx]))
    have e₁ : g.toOrderHom 1 = s.index.succ := Fin.ext (h₁.trans (by simp [hidx]))
    have hs := s.isIndex
    rw [prodStdSimplex.pairingCore.isIndex_succ] at hs
    obtain ⟨a₀, a₁, a₂⟩ := hs
    refine ⟨stdSimplex.obj₀Equiv.symm ((s.x.cast s.hd).simplex.2 s.index.castSucc),
      Prod.ext (stdSimplex.objEquiv.injective ?_) (stdSimplex.objEquiv.injective ?_)⟩
    · ext i
      fin_cases i
      · exact congrArg Fin.val ((congrArg _ e₀).trans a₀)
      · exact congrArg Fin.val ((congrArg _ e₁).trans a₁)
    · ext i
      fin_cases i
      · exact congrArg Fin.val (congrArg (s.x.cast s.hd).simplex.2 e₀)
      · exact congrArg Fin.val ((congrArg (s.x.cast s.hd).simplex.2 e₁).trans a₂)
  exact key _ (P.type₁_pairing s).symm _ _ g h₀ h₁

/-- A map lifting the boundaries of all simplices of positive dimension lifts every inclusion
of a subcomplex, if it also lifts that of the point unless all vertices are included. -/
theorem hasLiftingProperty_of_boundary {E G : SSet.{u}} (q : E ⟶ G)
    (hq : ∀ n : ℕ, HasLiftingProperty (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι q)
    (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∉ A.obj _ →
      HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι q) :
    HasLiftingProperty A.ι q := by
  let P := (MorphismProperty.ofHoms fun _ : Unit ↦ q).llp
  have hcell : ∀ (d : ℕ) (c : relativeCellComplexOfMono.Cell A.ι d),
      HasLiftingProperty (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι q := fun d c ↦
    match d, c with
    | 0, c => hA c.simplex fun h ↦ c.notMem ⟨⟨c.simplex, h⟩, rfl⟩
    | n + 1, _ => hq n
  have hl : ∀ d, P (relativeCellComplexOfMono.l A.ι d) := fun d _ _ _ ⟨_⟩ ↦ by
    refine ⟨fun {u v} sq ↦ ?_⟩
    have h : ∀ c : relativeCellComplexOfMono.Cell A.ι d, ∃ τ : (Δ[d] : SSet.{u}) ⟶ E,
        (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ τ = c.ιSigmaBoundary ≫ u ∧
          τ ≫ q = c.ιSigmaStdSimplex ≫ v := fun c ↦ by
      have := hcell d c
      have sq' : CommSq (c.ιSigmaBoundary ≫ u) (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι q
          (c.ιSigmaStdSimplex ≫ v) := ⟨by rw [Category.assoc, sq.w, c.ι_l_assoc]⟩
      exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
    choose τ h₁ h₂ using h
    refine CommSq.HasLift.mk' ⟨Sigma.desc τ, Sigma.hom_ext _ _ fun c ↦ ?_,
      Sigma.hom_ext _ _ fun c ↦ ?_⟩
    · exact (c.ι_l_assoc _).trans ((congrArg (_ ≫ ·) (Sigma.ι_desc τ c)).trans (h₁ c))
    · exact ((Sigma.ι_desc_assoc τ c q).trans (h₂ c))
  exact MorphismProperty.transfiniteCompositionsOfShape_le P ℕ A.ι
    ⟨{ toTransfiniteCompositionOfShape :=
          (relativeCellComplexOfMono A.ι).toTransfiniteCompositionOfShape
       map_mem := fun d _ ↦ P.of_isPushout
          (relativeCellComplexOfMono.isPushout A.ι d) (hl d) }⟩ _ ⟨()⟩

variable {F : S ⟶ S'}

/-- Pointwise invertible arrows, to the arrows below with a lift of their starting point. -/
noncomputable def invertibleArrowsOver (F : S ⟶ S') : (invertibleArrows S : SSet.{u}) ⟶
    pullback (Canon.evalVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) S') F :=
  pullback.lift ((invertibleArrows S).ι ≫ (ihom (Δ[1] : SSet.{u})).map F)
    ((invertibleArrows S).ι ≫ Canon.evalVertex (stdSimplex.obj₀Equiv.symm 0) S)
    (by rw [Category.assoc, Category.assoc, Canon.ihom_map_evalVertex])

variable [InnerFibration F] (hF : HasEquivalenceHornLifts F)

include hF

/-- Pointwise invertible arrows lift the boundaries of simplices of positive dimension over the
arrows below. -/
theorem hasLiftingProperty_invertibleArrowsOver (n : ℕ) : HasLiftingProperty
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (invertibleArrowsOver F) := by
  refine ⟨fun {u v} sq ↦ ?_⟩
  let f : (Δ[1] : SSet.{u}) ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ S :=
    uncurry (u ≫ (invertibleArrows S).ι)
  let H' : (Δ[1] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u}) ⟶ S' := uncurry (v ≫ pullback.fst _ _)
  let f₀ : (Δ[n + 1] : SSet.{u}) ⟶ S := v ≫ pullback.snd _ _
  have hf : IsPointwiseInvertible f := (range_le_invertibleArrows_iff _).1 (by
    rintro m _ ⟨a, rfl⟩
    exact (u.app m a).2)
  have hfF : f ≫ F = (Δ[1] : SSet.{u}) ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫
      H' := by
    rw [← uncurry_natural_right, ← uncurry_natural_left, Category.assoc]
    have := sq.w =≫ pullback.fst _ _
    simpa [invertibleArrowsOver] using congrArg uncurry this
  have hv : atTime 0 (∂Δ[n + 1] : SSet.{u}) ≫ f =
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ f₀ := by
    rw [← Canon.comp_evalVertex, Category.assoc]
    have := sq.w =≫ pullback.snd _ _
    simpa [invertibleArrowsOver] using this
  have hH' : atTime 0 (Δ[n + 1] : SSet.{u}) ≫ H' = f₀ ≫ F := by
    rw [← Canon.comp_evalVertex, Category.assoc, pullback.condition, ← Category.assoc]
  have hmem : ∀ {m : SimplexCategoryᵒᵖ} (x : (Λ[1, 0] : SSet.{u}).obj m),
      x.1 = (const (stdSimplex.obj₀Equiv.symm 0)).app m x.1 := fun {m} x ↦ by
    obtain ⟨c, hc, h⟩ := exists_missing_of_mem_horn x.2
    apply stdSimplex.objEquiv.injective
    ext k
    have := h k
    revert this
    change _ → (stdSimplex.asOrderHom x.1 k : ℕ) = ((0 : Fin 2) : ℕ)
    generalize stdSimplex.asOrderHom x.1 k = z
    revert hc
    fin_cases c <;> fin_cases z <;> simp
  have w : (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (∂Δ[n + 1] : SSet.{u}) ≫ f =
      (Λ[1, 0] : SSet.{u}) ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫
        snd _ _ ≫ f₀ := by
    ext m ⟨x, y⟩
    refine (congrArg (f.app m) (Prod.ext (hmem x) rfl :
      ((x.1, y) : ((Δ[1] : SSet.{u}) ⊗ (∂Δ[n + 1] : SSet.{u})).obj m) = (_, y))).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hv m) y
  have pw := Subcomplex.unionProd.isPushout (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) ∂Δ[n + 1]
  let g := pw.desc f (snd _ _ ≫ f₀) w
  have hgF : g ≫ F = (Subcomplex.unionProd _ _).ι ≫ H' := by
    refine pw.hom_ext ?_ ?_
    · rw [pw.inl_desc_assoc, hfF, Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [pw.inr_desc_assoc, Category.assoc, Subcomplex.unionProd.ι₂_ι_assoc]
      ext m ⟨x, y⟩
      refine Eq.trans ?_ (congrArg (H'.app m) (Prod.ext (hmem x).symm rfl :
        ((_, y) : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u})).obj m) = (x.1, y)))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hH'.symm m) y
  have hvert : ∀ c : (Δ[n + 1] : SSet.{u}) _⦋0⦌, c ∈ (∂Δ[n + 1] : (Δ[n + 1] :
      SSet.{u}).Subcomplex).obj _ := fun c ↦ by
    rw [boundary_obj_eq_univ 0 (n + 1)]
    trivial
  let P := prodStdSimplex.pairingCore.{u} (0 : Fin 1) (n + 1)
  obtain ⟨φ, hφ, hφF⟩ := P.pairing.exists_lift hF (fun b ↦ Or.inl ⟨trivial, hvert _⟩) g H' hgF
    (fun x ↦ P.index_ne_last (fun s ↦ Fin.castSucc_ne_last _) x rfl) (fun x hx e he₀ he₁ ↦ by
      obtain ⟨c, hz⟩ := exists_eq_traced_edge x hx e he₀ he₁
      have hmem : ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u})).map e.op
          ((P.pairing.p x).1.cast (P.pairing.isUniquelyCodimOneFace x).dim_eq).simplex ∈
            (Subcomplex.unionProd (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) ∂Δ[n + 1]).obj _ := by
        rw [show ((Δ[1] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u})).map e.op _ = _ from hz]
        exact Or.inl ⟨trivial, (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).map _ (hvert c)⟩
      refine ⟨hmem, ?_⟩
      have : g.app _ ⟨_, hmem⟩ = cylinderEdge f ⟨c, hvert c⟩ := by
        refine Eq.trans (congrArg (g.app _) (Subtype.ext hz :
          (⟨_, hmem⟩ : (Subcomplex.unionProd _ _ : SSet.{u}) _⦋1⦌) =
            (Subcomplex.unionProd.ι₁ _ _).app _ (_, (∂Δ[n + 1] : SSet.{u}).σ 0 ⟨c, hvert c⟩))) ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (pw.inl_desc f _ w) _) _
      exact this ▸ hf _)
  have hinv : IsPointwiseInvertible φ := fun c ↦ by
    have := hf ⟨c, hvert c⟩
    rw [← pw.inl_desc f (snd _ _ ≫ f₀) w,
      show pw.desc f (snd _ _ ≫ f₀) w = _ from hφ.symm] at this
    exact this
  have h₁ := congrArg (Subcomplex.unionProd.ι₁ _ _ ≫ ·) hφ
  have h₂ := congrArg (Subcomplex.unionProd.ι₂ _ _ ≫ ·) hφ
  simp only [g, IsPushout.inl_desc, IsPushout.inr_desc, Subcomplex.unionProd.ι₁_ι_assoc,
    Subcomplex.unionProd.ι₂_ι_assoc] at h₁ h₂
  let l : (Δ[n + 1] : SSet.{u}) ⟶ invertibleArrows S := Subcomplex.lift (curry φ)
    ((range_le_invertibleArrows_iff _).2 (by rwa [uncurry_curry]))
  refine CommSq.HasLift.mk' ⟨l, ?_, pullback.hom_ext ?_ ?_⟩
  · rw [← cancel_mono (invertibleArrows S).ι, Category.assoc, Subcomplex.lift_ι]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    exact h₁
  · rw [Category.assoc, invertibleArrowsOver, pullback.lift_fst, Subcomplex.lift_ι_assoc]
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry]
    exact hφF
  · rw [Category.assoc, invertibleArrowsOver, pullback.lift_snd, Subcomplex.lift_ι_assoc,
      Canon.comp_evalVertex, uncurry_curry]
    ext m y
    have : (const (stdSimplex.obj₀Equiv.symm 0)).app m y ∈
        (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
      mem_horn_of_missing _ (1 : Fin 2) (by decide) fun k h ↦ Fin.zero_ne_one (n := 0) h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ m)
      ((⟨_, this⟩, y) : ((Λ[1, 0] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u})).obj m)

/-- Pointwise invertible homotopies lift forwards, relative to a subcomplex with all vertices or
else if invertible edges lift. -/
theorem exists_cylinder_lift (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∉ A.obj _ →
      HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (invertibleArrowsOver F))
    (f₀ : B ⟶ S)
    (h : Δ[1] ⊗ (A : SSet.{u}) ⟶ S) (hh : IsPointwiseInvertible h)
    (h₀ : atTime 0 (A : SSet.{u}) ≫ h = A.ι ≫ f₀) (H' : Δ[1] ⊗ B ⟶ S')
    (w₀ : atTime 0 B ≫ H' = f₀ ≫ F) (w : h ≫ F = (Δ[1] : SSet.{u}) ◁ A.ι ≫ H') :
    ∃ H : Δ[1] ⊗ B ⟶ S, atTime 0 B ≫ H = f₀ ∧ (Δ[1] : SSet.{u}) ◁ A.ι ≫ H = h ∧
      H ≫ F = H' ∧ IsPointwiseInvertible H := by
  let u : (A : SSet.{u}) ⟶ invertibleArrows S :=
    Subcomplex.lift (curry h) ((range_le_invertibleArrows_iff _).2 (by rwa [uncurry_curry]))
  let v : B ⟶ pullback (Canon.evalVertex (stdSimplex.obj₀Equiv.symm 0 :
      (Δ[1] : SSet.{u}) _⦋0⦌) S') F :=
    pullback.lift (curry H') f₀ (by rw [Canon.comp_evalVertex, uncurry_curry]; exact w₀)
  have sq : CommSq u A.ι (invertibleArrowsOver F) v := ⟨pullback.hom_ext (by
      rw [Category.assoc, Category.assoc, invertibleArrowsOver, pullback.lift_fst,
        pullback.lift_fst, Subcomplex.lift_ι_assoc]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry, w]) (by
      rw [Category.assoc, Category.assoc, invertibleArrowsOver, pullback.lift_snd,
        pullback.lift_snd, Subcomplex.lift_ι_assoc, Canon.comp_evalVertex, uncurry_curry, h₀])⟩
  have := hasLiftingProperty_of_boundary _ (hasLiftingProperty_invertibleArrowsOver hF) A hA
  refine ⟨uncurry (sq.lift ≫ (invertibleArrows S).ι), ?_, ?_, ?_,
    (range_le_invertibleArrows_iff _).1 ?_⟩
  · rw [← Canon.comp_evalVertex, Category.assoc]
    have e := sq.fac_right =≫ pullback.snd _ _
    rw [Category.assoc, pullback.lift_snd] at e
    dsimp only [invertibleArrowsOver] at e
    rw [pullback.lift_snd] at e
    exact e
  · rw [← uncurry_natural_left, sq.fac_left_assoc, Subcomplex.lift_ι, uncurry_curry]
  · rw [← uncurry_natural_right, Category.assoc]
    have e := sq.fac_right =≫ pullback.fst _ _
    rw [Category.assoc, pullback.lift_fst] at e
    dsimp only [invertibleArrowsOver] at e
    rw [pullback.lift_fst] at e
    exact (congrArg uncurry e).trans (uncurry_curry _)
  · rintro m _ ⟨a, rfl⟩
    exact (sq.lift.app m a).2

omit hF in
variable [Quasicategory S] in
/-- The far end of a pointwise invertible homotopy sends an edge to an equivalence when the near
end does. -/
theorem IsPointwiseInvertible.isEquivalenceEdge_atTime_one {H : Δ[1] ⊗ C ⟶ S}
    (hH : IsPointwiseInvertible H) (e : C _⦋1⦌)
    (he : IsEquivalenceEdge_o (Edge.mk' ((atTime 0 C ≫ H).app _ e))) :
    IsEquivalenceEdge_o (Edge.mk' ((atTime 1 C ≫ H).app _ e)) := by
  let x : Fin 2 → ((Δ[1] : SSet.{u}) ⊗ C) _⦋2⦌ := fun j ↦
    (stdSimplex.objEquiv.symm (SimplexCategory.σ j), C.σ j.rev e)
  have face : ∀ (j : Fin 2) (i : Fin 3), S.δ i (H.app _ (x j)) = H.app _
      ((Δ[1] : SSet.{u}).δ i (x j).1, C.δ i (x j).2) := fun j i ↦
    (NatTrans.naturality_apply H _ _).symm
  have hdiag : IsEquivalenceEdge_o (Edge.mk' (S.δ 1 (H.app _ (x 0)))) := by
    refine (Canon.isEquivalenceEdge_triangle _ ?_).1 ?_
    · rw [face]
      refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (hH (C.δ 0 e))
      refine Eq.symm ?_
      refine congrArg (H.app _) (Prod.ext (stdSimplex.objEquiv.injective ?_) ?_)
      · ext i; fin_cases i <;> rfl
      · exact C.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e
    · rw [face]
      refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ he
      refine Eq.symm ?_
      refine congrArg (H.app _) (Prod.ext (stdSimplex.objEquiv.injective ?_) ?_)
      · ext i; fin_cases i <;> rfl
      · exact C.δ_comp_σ_succ_apply (i := 1) e
  have hdiag' : IsEquivalenceEdge_o (Edge.mk' (S.δ 1 (H.app _ (x 1)))) := by
    rw [face] at hdiag ⊢
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ hdiag
    refine Eq.symm ?_
    refine congrArg (H.app _) (Prod.ext (stdSimplex.objEquiv.injective ?_) ?_)
    · ext i; fin_cases i <;> rfl
    · exact (C.δ_comp_σ_succ_apply (i := 0) e).trans (C.δ_comp_σ_self_apply (i := 1) e).symm
  have := (Canon.isEquivalenceEdge_triangle_left _ ?_).2 hdiag'
  · rw [face] at this
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ this
    refine Eq.symm ?_
    refine congrArg (H.app _) (Prod.ext (stdSimplex.objEquiv.injective ?_) ?_)
    · ext i; fin_cases i <;> rfl
    · exact (C.δ_comp_σ_self_apply (i := 0) e).symm
  · rw [face]
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (hH (C.δ 1 e))
    refine Eq.symm ?_
    refine congrArg (H.app _) (Prod.ext (stdSimplex.objEquiv.injective ?_) ?_)
    · ext i; fin_cases i <;> rfl
    · exact C.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e

variable [Quasicategory S] in
/-- A map joined to the restriction of a second one by a pointwise invertible homotopy extends
over the far end of a homotopy below, to a map carrying into equivalences every edge that the
second carries into one. -/
theorem exists_lift_of_homotopy (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∉ A.obj _ →
      HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (invertibleArrowsOver F))
    (f : (A : SSet.{u}) ⟶ S) (g : B ⟶ S)
    (h : Δ[1] ⊗ (A : SSet.{u}) ⟶ S) (hh : IsPointwiseInvertible h)
    (h₀ : atTime 0 (A : SSet.{u}) ≫ h = A.ι ≫ g) (h₁ : atTime 1 (A : SSet.{u}) ≫ h = f)
    (H' : Δ[1] ⊗ B ⟶ S') (w₀ : atTime 0 B ≫ H' = g ≫ F)
    (w : h ≫ F = (Δ[1] : SSet.{u}) ◁ A.ι ≫ H') :
    ∃ G : B ⟶ S, A.ι ≫ G = f ∧ G ≫ F = atTime 1 B ≫ H' ∧
      ∀ e, IsEquivalenceEdge_o (Edge.mk' (g.app _ e)) →
        IsEquivalenceEdge_o (Edge.mk' (G.app _ e)) := by
  obtain ⟨H, hH₀, hHA, hHF, hH⟩ := exists_cylinder_lift hF A hA g h hh h₀ H' w₀ w
  refine ⟨atTime 1 B ≫ H, ?_, by rw [Category.assoc, hHF],
    fun e he ↦ hH.isEquivalenceEdge_atTime_one e (by rwa [hH₀])⟩
  rw [← h₁, ← hHA, ← Category.assoc, ← Category.assoc]
  rfl

section

omit hF

variable [Quasicategory S] (hS : HasEquivalenceHornFillers S)

omit [Quasicategory S] in
/-- Over a point invertible edges start anywhere. -/
theorem hasLiftingProperty_invertibleArrowsOver_point :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (invertibleArrowsOver (terminal.from S)) := ⟨fun {_ v} _ ↦ by
  let f₀ : (Δ[0] : SSet.{u}) ⟶ S := v ≫ pullback.snd _ _
  let l : (Δ[0] : SSet.{u}) ⟶ invertibleArrows S :=
    Subcomplex.lift (curry (snd _ _ ≫ f₀)) ((range_le_invertibleArrows_iff _).2 fun c ↦ by
      rw [uncurry_curry]
      show IsEquivalenceEdge_o (Edge.mk' (f₀.app _ ((Δ[0] : SSet.{u}).σ 0 c)))
      rw [show f₀.app _ ((Δ[0] : SSet.{u}).σ 0 c) = S.σ 0 (f₀.app _ c) from
        NatTrans.naturality_apply f₀ _ c]
      exact isEquivalenceEdge_σ _)
  refine CommSq.HasLift.mk' ⟨l, boundary.hom_ext₀, pullback.hom_ext ?_ ?_⟩
  · exact uncurry_injective (Eq.trans (uncurry_natural_left _ _)
      (terminal.hom_ext _ _ : _ = uncurry (v ≫ pullback.fst _ _)))
  · dsimp only [invertibleArrowsOver]
    rw [Category.assoc, pullback.lift_snd, Subcomplex.lift_ι_assoc, Canon.comp_evalVertex,
      uncurry_curry, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]⟩

include hS

/-- Maps extend forwards along pointwise invertible homotopies. -/
theorem exists_cylinder_extension (A : B.Subcomplex) (f₀ : B ⟶ S)
    (h : Δ[1] ⊗ (A : SSet.{u}) ⟶ S) (hh : IsPointwiseInvertible h)
    (h₀ : atTime 0 (A : SSet.{u}) ≫ h = A.ι ≫ f₀) :
    ∃ H : Δ[1] ⊗ B ⟶ S, atTime 0 B ≫ H = f₀ ∧ (Δ[1] : SSet.{u}) ◁ A.ι ≫ H = h ∧
      IsPointwiseInvertible H := by
  obtain ⟨H, h₁, h₂, -, h₄⟩ := exists_cylinder_lift hS.lifts_from A
    (fun _ _ ↦ hasLiftingProperty_invertibleArrowsOver_point) f₀ h hh h₀ (terminal.from _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  exact ⟨H, h₁, h₂, h₄⟩

/-- A map joined to the restriction of a second one by a pointwise invertible homotopy extends,
to a map carrying into equivalences every edge that the second carries into one. -/
theorem exists_extension_of_homotopy_o (A : B.Subcomplex) (f : (A : SSet.{u}) ⟶ S) (g : B ⟶ S)
    (h : Δ[1] ⊗ (A : SSet.{u}) ⟶ S) (hh : IsPointwiseInvertible h)
    (h₀ : atTime 0 (A : SSet.{u}) ≫ h = A.ι ≫ g) (h₁ : atTime 1 (A : SSet.{u}) ≫ h = f) :
    ∃ F : B ⟶ S, A.ι ≫ F = f ∧ ∀ e, IsEquivalenceEdge_o (Edge.mk' (g.app _ e)) →
      IsEquivalenceEdge_o (Edge.mk' (F.app _ e)) := by
  obtain ⟨G, h₂, -, h₃⟩ := exists_lift_of_homotopy hS.lifts_from A
    (fun _ _ ↦ hasLiftingProperty_invertibleArrowsOver_point) f g h hh h₀ h₁ (terminal.from _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  exact ⟨G, h₂, h₃⟩

end

end SSet
