import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.Corepresenting

/-!
# Fibre products of smooth affines

A left fibration over the points of a prestack with a strongly initial vertex is an affine over
it, and that affine is smooth when the point under the vertex is a smooth point.  Then its base
change along every affine has a strongly initial vertex, smooth over that affine; conversely this
property makes the point smooth.  So the fibre product of two affines smooth over the prestack is
an affine smooth over it: its vertex lies over a smooth point.

## Main results

* `DerivedGeometry.isEquivalence_pullback_map`: fibre products along equivalences over the base.
* `DerivedGeometry.Prestack.exists_smooth_baseChange`: base changes of smooth affines.
* `DerivedGeometry.Prestack.exists_smooth_fibreProduct`: fibre products of smooth affines.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)
open CategoryTheory.Limits

namespace DerivedGeometry

section

variable {K A A' S S' : SSet.{u}} {p : A ⟶ K} {p' : A' ⟶ K} {π : S ⟶ K} {π' : S' ⟶ K}

/-- The base change of an equivalence over the base along a left fibration is an equivalence. -/
theorem isEquivalence_pullback_map_snd (hπ : leftFibrations π) {φ : A ⟶ A'} (w : φ ≫ p' = p)
    (hφ : IsEquivalence φ) :
    IsEquivalence (Limits.pullback.map π p π p' (𝟙 S) φ (𝟙 K) (by simp) (by simp [w])) := by
  have sq : IsPullback (Limits.pullback.map π p π p' (𝟙 S) φ (𝟙 K) (by simp) (by simp [w]))
      (Limits.pullback.snd π p) (Limits.pullback.snd π p') φ := by
    refine IsPullback.of_right ?_ (Limits.pullback.lift_snd _ _ _) (IsPullback.of_hasPullback π p')
    rw [Limits.pullback.lift_fst, Category.comp_id, w]
    exact IsPullback.of_hasPullback π p
  have hF : leftFibrations (Limits.pullback.snd π p') :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) π p' hπ
  obtain ⟨hA, hA', g, -, hg⟩ := id hφ
  exact ((SSet.leftFibrations.isCoCartesianFibration hF).exists_isEquivalence_lift_of_isPullback
    sq hφ hg.symm).1

/-- The base change of an equivalence over the base along a left fibration, on the other side. -/
theorem isEquivalence_pullback_map_fst (hp : leftFibrations p) {φ : S ⟶ S'} (w : φ ≫ π' = π)
    (hφ : IsEquivalence φ) :
    IsEquivalence (Limits.pullback.map π p π' p φ (𝟙 A) (𝟙 K) (by simp [w]) (by simp)) := by
  have sq : IsPullback (Limits.pullback.map π p π' p φ (𝟙 A) (𝟙 K) (by simp [w]) (by simp))
      (Limits.pullback.fst π p) (Limits.pullback.fst π' p) φ := by
    refine IsPullback.of_right ?_ (Limits.pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback π' p).flip
    rw [Limits.pullback.lift_snd, Category.comp_id, w]
    exact (IsPullback.of_hasPullback π p).flip
  have hF : leftFibrations (Limits.pullback.fst π' p) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) π' p hp
  obtain ⟨hA, hA', g, -, hg⟩ := id hφ
  exact ((SSet.leftFibrations.isCoCartesianFibration hF).exists_isEquivalence_lift_of_isPullback
    sq hφ hg.symm).1

/-- **Fibre products along equivalences over the base are equivalences.** -/
theorem isEquivalence_pullback_map (hπ : leftFibrations π') (hp : leftFibrations p)
    {φ₁ : S ⟶ S'} (w₁ : φ₁ ≫ π' = π) (h₁ : IsEquivalence φ₁) {φ₂ : A ⟶ A'} (w₂ : φ₂ ≫ p' = p)
    (h₂ : IsEquivalence φ₂) :
    IsEquivalence (Limits.pullback.map π p π' p' φ₁ φ₂ (𝟙 K) (by simp [w₁]) (by simp [w₂])) := by
  have h := (isEquivalence_pullback_map_fst hp w₁ h₁).comp
    (isEquivalence_pullback_map_snd hπ w₂ h₂)
  refine Eq.mp (congrArg IsEquivalence ?_) h
  refine Limits.pullback.hom_ext ?_ ?_ <;>
    simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
      Limits.pullback.lift_snd_assoc, Category.comp_id]

end

namespace Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} [Quasicategory Y.points]

/-- An edge with the class of a smooth one is smooth. -/
theorem isSmooth_of_homMk_eq {x y : Y.points _⦋0⦌} {f g : SSet.Edge x y}
    (h : homMk (V := (truncation 2).obj Y.points) f.toTruncated = homMk g.toTruncated)
    (hg : animatedAlgebras.IsSmooth (Y.proj.app _ g.edge)) :
    animatedAlgebras.IsSmooth (Y.proj.app _ f.edge) := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff g (SSet.Edge.id y) f).2 ((congrArg
    (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans h.symm))
  have hid : animatedAlgebras.IsSmooth ((SSet.Edge.id y).map Y.proj).edge := by
    rw [SSet.Edge.map_edge, SSet.Edge.id_edge, SSet.σ_naturality_apply]
    exact animatedAlgebras.isSmooth_σ _
  have hg' : animatedAlgebras.IsSmooth (g.map Y.proj).edge := by
    rw [SSet.Edge.map_edge]
    exact hg
  have hf := animatedAlgebras.IsSmooth.comp (s.map Y.proj) hg' hid
  rw [SSet.Edge.map_edge] at hf
  exact hf

/-- The edge of an object of the slice has the class of every edge to it from the identity. -/
theorem homMk_slicePointEdge {a : Y.points _⦋0⦌}
    {x : (altSlice (SSet.const a : Δ[0] ⟶ Y.points)) _⦋0⦌}
    (ω : SSet.Edge (altSlice.coconeVertexOf
      (p := (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)) (SSet.const a) a
      (SSet.comp_const _ _) (SSet.comp_const _ _)) x)
    (hid : (altSlice.forget (SSet.const a : Δ[0] ⟶ Y.points)).app _ (altSlice.coconeVertexOf
      (p := (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)) (SSet.const a) a
      (SSet.comp_const _ _) (SSet.comp_const _ _)) = a) :
    homMk (V := (truncation 2).obj Y.points) ((forgetEdge ω).ofEq hid rfl).toTruncated =
      homMk (slicePointEdge x).toTruncated := by
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge ω
  have t' : SSet.Edge.CompStruct (SSet.Edge.id a) ((forgetEdge ω).ofEq hid rfl)
      (slicePointEdge x) := t.ofEq
    ((congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans
      (congrArg (fun f => Y.points.map f a) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))))
      rfl rfl
  exact (Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _).symm).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t'⟩))

variable {A S : SSet.{u + 1}} {p : A ⟶ Y.points} {π : S ⟶ Y.points}

/-- **Base changes of smooth affines.**  The fibre product of a smooth affine with an affine has
a strongly initial vertex, and every edge to it from the vertex of the affine is smooth. -/
theorem exists_smooth_baseChange (hp : leftFibrations p) {s : A _⦋0⦌} (hs : IsStronglyInitial s)
    (hsm : IsSmoothPoint Y (p.app _ s)) (hπ : leftFibrations π) {t : S _⦋0⦌}
    (ht : IsStronglyInitial t) :
    ∃ v : (Limits.pullback π p : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial v ∧
      ∀ e : SSet.Edge t ((Limits.pullback.fst π p).app _ v),
        animatedAlgebras.IsSmooth (Y.proj.app _ (e.map π).edge) := by
  let fa := altSlice.forget (SSet.const (π.app _ t) : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)
  let fb := altSlice.forget (SSet.const (p.app _ s) : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)
  obtain ⟨c, hc, hcS⟩ := hsm.4 (π.app _ t)
  obtain ⟨φ₁, w₁, hφ₁⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hπ fa
    (HomInitial.isStronglyInitial_identity (π.app _ t)) t (SSet.yonedaEquiv_const _).symm
  obtain ⟨φ₂, w₂, hφ₂⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hp fb
    (HomInitial.isStronglyInitial_identity (p.app _ s)) s (SSet.yonedaEquiv_const _).symm
  have hM : IsEquivalence
      (Limits.pullback.map fa fb π p φ₁ φ₂ (𝟙 Y.points) (by simp [w₁]) (by simp [w₂])) :=
    isEquivalence_pullback_map hπ (altSlice.leftFibrations_forget _) w₁
      (SSet.leftFibrations.isEquivalence_of_isStronglyInitial (altSlice.leftFibrations_forget _)
        hπ φ₁ w₁ (HomInitial.isStronglyInitial_identity _)
        (Eq.mpr (congrArg IsStronglyInitial hφ₁) ht)) w₂
      (SSet.leftFibrations.isEquivalence_of_isStronglyInitial (altSlice.leftFibrations_forget _)
        hp φ₂ w₂ (HomInitial.isStronglyInitial_identity _)
        (Eq.mpr (congrArg IsStronglyInitial hφ₂) hs))
  let i := (isPullback_fibreProduct fb fa).flip.isoPullback
  let c' : (Limits.pullback fa fb : SSet.{u + 1}) _⦋0⦌ := i.hom.app _ c
  have hc' : IsStronglyInitial c' := (isStronglyInitial_app_iff_of_isIso i.hom c).2 hc
  let M := Limits.pullback.map fa fb π p φ₁ φ₂ (𝟙 Y.points) (by simp [w₁]) (by simp [w₂])
  refine ⟨M.app _ c', hM.isStronglyInitial_app hc', fun e => ?_⟩
  obtain ⟨ω⟩ := (HomInitial.isStronglyInitial_identity (π.app _ t)).nonempty_edge c.1.2
  have hM₁ : (Limits.pullback.fst π p).app _ (M.app _ c') = φ₁.app _ c.1.2 := by
    have h : i.hom ≫ M ≫ Limits.pullback.fst π p =
        ((fibreProduct fb fa).ι ≫ snd _ _) ≫ φ₁ := by
      rw [Limits.pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) c
  let e₁ : SSet.Edge t (φ₁.app _ c.1.2) := e.ofEq rfl hM₁
  let e₂ : SSet.Edge t (φ₁.app _ c.1.2) := (ω.map φ₁).ofEq hφ₁ rfl
  obtain ⟨τ⟩ := ht.nonempty_compStruct e₂ (SSet.Edge.id _) e₁
  have hπφ : ∀ z, π.app (op ⦋0⦌) (φ₁.app _ z) = fa.app _ z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app w₁ (op ⦋0⦌)) z
  have hπφ₁ : π.app (op ⦋1⦌) (φ₁.app _ ω.edge) = fa.app _ ω.edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w₁ (op ⦋1⦌)) ω.edge
  have h₂ : animatedAlgebras.IsSmooth ((e₂.map π).map Y.proj).edge := by
    have hω := isSmooth_of_homMk_eq (homMk_slicePointEdge ω (SSet.yonedaEquiv_const _)) hcS
    rw [SSet.Edge.map_edge, SSet.Edge.map_edge]
    exact Eq.mpr (congrArg (fun z => animatedAlgebras.IsSmooth (Y.proj.app _ z)) hπφ₁) hω
  have hid : animatedAlgebras.IsSmooth
      (((SSet.Edge.id (φ₁.app _ c.1.2)).map π).map Y.proj).edge := by
    rw [SSet.Edge.map_edge, SSet.Edge.map_edge, SSet.Edge.id_edge, SSet.σ_naturality_apply,
      SSet.σ_naturality_apply]
    exact animatedAlgebras.isSmooth_σ _
  have he := animatedAlgebras.IsSmooth.comp ((τ.map π).map Y.proj) h₂ hid
  rw [SSet.Edge.map_edge] at he
  exact he

/-- An affine whose base changes all have smooth strongly initial vertices lies over a smooth
point. -/
theorem isSmoothPoint_of_baseChanges (hp : leftFibrations p) {s : A _⦋0⦌}
    (hs : IsStronglyInitial s)
    (h : ∀ (a : Y.points _⦋0⦌),
      ∃ v : (Limits.pullback (altSlice.forget (SSet.const a : Δ[0] ⟶ Y.points)) p :
          SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial v ∧ ∀ e : SSet.Edge (altSlice.coconeVertexOf
          (p := (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)) (SSet.const a) a
          (SSet.comp_const _ _) (SSet.comp_const _ _))
          ((Limits.pullback.fst (altSlice.forget (SSet.const a : Δ[0] ⟶ Y.points)) p).app _ v),
          animatedAlgebras.IsSmooth
            (Y.proj.app _ (e.map (altSlice.forget (SSet.const a : Δ[0] ⟶ Y.points))).edge)) :
    IsSmoothPoint Y (p.app _ s) := by
  have hY : leftFibrations Y.proj := by
    exact Y.2
  have hQ : Quasicategory (animatedAlgebras k) := by
    apply animatedAlgebras.quasicategory
  unfold IsSmoothPoint
  refine ⟨hQ, hY, MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
    (altSlice.leftFibrations_forget _) hY, fun a => ?_⟩
  obtain ⟨v, hv, hve⟩ := h a
  let fa := altSlice.forget (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)
  let fb := altSlice.forget (SSet.const (p.app _ s) : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)
  obtain ⟨ψ, w, hψ⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (altSlice.leftFibrations_forget _) p hs
    (altSlice.coconeVertexOf (p := (SSet.const (p.app _ s) : (Δ[0] : SSet.{u + 1}) ⟶ Y.points))
      (SSet.const (p.app _ s)) (p.app _ s) (SSet.comp_const _ _) (SSet.comp_const _ _))
    (SSet.yonedaEquiv_const _)
  have hψe := SSet.leftFibrations.isEquivalence_of_isStronglyInitial hp
    (altSlice.leftFibrations_forget _) ψ w hs
    (hψ ▸ HomInitial.isStronglyInitial_identity (p.app _ s))
  let N := Limits.pullback.map fa p fa fb (𝟙 _) ψ (𝟙 Y.points) (by simp) (by simp [fb, w])
  have hN : IsEquivalence N :=
    isEquivalence_pullback_map_snd (altSlice.leftFibrations_forget _) w hψe
  let i := (isPullback_fibreProduct fb fa).flip.isoPullback
  refine ⟨i.inv.app _ (N.app _ v),
    (isStronglyInitial_app_iff_of_isIso i.inv _).2 (hN.isStronglyInitial_app hv), ?_⟩
  have h₁ : N ≫ i.inv ≫ (fibreProduct fb fa).ι ≫ snd _ _ = Limits.pullback.fst fa p := by
    rw [IsPullback.isoPullback_inv_fst, Limits.pullback.lift_fst, Category.comp_id]
  have h₁' := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) v
  obtain ⟨ω⟩ := (HomInitial.isStronglyInitial_identity a).nonempty_edge
    (i.inv.app _ (N.app _ v)).1.2
  have hω := hve (ω.ofEq rfl h₁')
  rw [SSet.Edge.map_edge] at hω
  have hg : animatedAlgebras.IsSmooth (Y.proj.app _
      ((forgetEdge ω).ofEq (SSet.yonedaEquiv_const a) rfl).edge) := hω
  have hf := isSmooth_of_homMk_eq
    (homMk_slicePointEdge ω (SSet.yonedaEquiv_const a)).symm hg
  exact hf

variable {A₂ : SSet.{u + 1}} {p₂ : A₂ ⟶ Y.points}

/-- **Fibre products of smooth affines are smooth affines.** -/
theorem exists_smooth_fibreProduct (hp : leftFibrations p) {s : A _⦋0⦌}
    (hs : IsStronglyInitial s) (hsm : IsSmoothPoint Y (p.app _ s)) (hp₂ : leftFibrations p₂)
    {s₂ : A₂ _⦋0⦌} (hs₂ : IsStronglyInitial s₂) (hsm₂ : IsSmoothPoint Y (p₂.app _ s₂)) :
    ∃ v : (Limits.pullback p p₂ : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial v ∧
      IsSmoothPoint Y ((Limits.pullback.fst p p₂ ≫ p).app _ v) := by
  obtain ⟨v, hv, -⟩ := exists_smooth_baseChange hp₂ hs₂ hsm₂ hp hs
  refine ⟨v, hv, isSmoothPoint_of_baseChanges
    (SSet.leftFibrations.fst_comp_pullback hp hp₂) hv fun a => ?_⟩
  let fa := altSlice.forget (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)
  have hfa : leftFibrations fa := altSlice.leftFibrations_forget _
  have hid := HomInitial.isStronglyInitial_identity (X := Y.points) a
  obtain ⟨v₁, hv₁, he₁⟩ := exists_smooth_baseChange hp hs hsm hfa hid
  have hcond := Limits.pullback.condition (f := fa) (g := p)
  obtain ⟨v₂, hv₂, he₂⟩ := exists_smooth_baseChange
    (π := Limits.pullback.snd fa p ≫ p) hp₂ hs₂ hsm₂
    (Eq.mp (congrArg (fun f => leftFibrations f) hcond)
      (SSet.leftFibrations.fst_comp_pullback hfa hp)) hv₁
  let i := Limits.pullbackAssoc fa p p p₂
  refine ⟨i.hom.app _ v₂, (isStronglyInitial_app_iff_of_isIso i.hom v₂).2 hv₂, fun e => ?_⟩
  have hi : (Limits.pullback.fst fa (Limits.pullback.fst p p₂ ≫ p)).app _ (i.hom.app _ v₂) =
      (Limits.pullback.fst fa p).app _
        ((Limits.pullback.fst (Limits.pullback.snd fa p ≫ p) p₂).app _ v₂) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (Limits.pullbackAssoc_hom_fst fa p p p₂) (op ⦋0⦌)) v₂
  obtain ⟨a₁⟩ := hid.nonempty_edge ((Limits.pullback.fst fa p).app _ v₁)
  obtain ⟨a₂⟩ := hv₁.nonempty_edge
    ((Limits.pullback.fst (Limits.pullback.snd fa p ≫ p) p₂).app _ v₂)
  obtain ⟨τ⟩ := hid.nonempty_compStruct a₁ (a₂.map (Limits.pullback.fst fa p)) (e.ofEq rfl hi)
  have h₁ : animatedAlgebras.IsSmooth ((a₁.map fa).map Y.proj).edge := by
    rw [SSet.Edge.map_edge]
    exact he₁ a₁
  have h₂ : animatedAlgebras.IsSmooth
      (((a₂.map (Limits.pullback.fst fa p)).map fa).map Y.proj).edge := by
    rw [SSet.Edge.map_edge]
    have hE : ((a₂.map (Limits.pullback.fst fa p)).map fa).edge =
        (a₂.map (Limits.pullback.snd fa p ≫ p)).edge :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hcond (op ⦋1⦌)) a₂.edge
    rw [hE]
    exact he₂ a₂
  have he := animatedAlgebras.IsSmooth.comp ((τ.map fa).map Y.proj) h₁ h₂
  rw [SSet.Edge.map_edge] at he
  exact he

end Prestack

end DerivedGeometry
