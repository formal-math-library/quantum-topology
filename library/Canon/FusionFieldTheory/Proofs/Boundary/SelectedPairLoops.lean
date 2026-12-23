/-
The selection by loops of which only the composition law is known.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedCapLoops
import Canon.Lemmas.FusionFieldTheory.Boundary.ProductInvertible

/-!
# The selection by loops of pairs

Let loops at the middle of two halves between a boundary `c` and the regular boundary of `Vec_G^ω`
compose as the elements of `G` and have different classes for different elements. Then each is
invertible, so a translation by a pair of lines. Absorbed into a half with value a moved
generator, the pair fixes the generator after the move, and exactly one pair of lines does so in
each second degree. So the second degree is an automorphism of `G`, and the selection at a cap
applies to the loops indexed by it.

* `FusionFieldTheory.Boundary.exists_mulEquiv_of_fixed_generator`: the second degrees.
* `FusionFieldTheory.Boundary.exists_selected_pair_loops`: **the selection by pairs.**
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat TensorCat.FinBimodCat
  TensorCat.VecG MonoidalOpposite
open FusionFieldTheory.Dualizable (HomTransfer)
open scoped Bicategory CategoryTheory.MonoidalCategory.MonoidalRightAction

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)

include P in
/-- The unit of the product is simple. -/
theorem simple_unit_product
    (hC : ∀ S : (VecG.finTensorCat k ω).carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    Simple (𝟙_ E.carrier) := by
  have := simple_unit_vecG (k := k) ω
  have : Simple (𝟙_ (VecG.finTensorCat k ω).mop.carrier) := simple_unit_mop
  have : Simple (((Functor.curry.obj P.functor).obj (𝟙_ (VecG.finTensorCat k ω).carrier)).obj
      (𝟙_ (VecG.finTensorCat k ω).mop.carrier)) :=
    Dualizable.simple_obj_obj_of_scalar_endomorphisms P.isDeligneTensorProduct _ _
      (Dualizable.exists_eq_smul_id_mop hC _ inferInstance)
  have : Simple (P.functor.obj (𝟙_ (VecG.finTensorCat k ω).carrier,
      𝟙_ (VecG.finTensorCat k ω).mop.carrier)) := this
  exact Simple.of_iso (Functor.Monoidal.εIso P.functor)

/-- An object with a two-sided inverse is a pair, when the unit is simple. -/
theorem exists_pair_of_tensor_iso_unit [IsSemisimple E.carrier] [Simple (𝟙_ E.carrier)]
    {e e' : E.carrier} (i : e ⊗ e' ≅ 𝟙_ E.carrier) (i' : e' ⊗ e ≅ 𝟙_ E.carrier) :
    ∃ a b, Nonempty (e ≅ P.functor.obj (single k ω a, mop (single k ω b))) := by
  have : Simple ((tensorRight e').obj e) := Simple.of_iso i
  refine exists_iso_pair_of_simple_obj P (tensorRight e') fun a b _ _ _ h => ?_
  obtain ⟨j⟩ := nonempty_pair_tensor_inv P a b
  refine id_nonzero (𝟙_ E.carrier) ((IsZero.iff_id_eq_zero _).1 (IsZero.of_iso ?_ j.symm))
  exact (tensorRight (P.functor.obj (single k ω a⁻¹, mop (single k ω b⁻¹)))).map_isZero
    (((tensorRight e).map_isZero h).of_iso ((MonoidalCategoryStruct.rightUnitor _).symm ≪≫
      MonoidalCategory.whiskerLeftIso _ i'.symm ≪≫
        (MonoidalCategoryStruct.associator _ _ _).symm))

/-- Isomorphic pairs have one pair of degrees. -/
theorem eq_of_iso_pair [Simple (𝟙_ E.carrier)] {a b a' b' : G}
    (e : P.functor.obj (single k ω a, mop (single k ω b)) ≅
      P.functor.obj (single k ω a', mop (single k ω b'))) : a = a' ∧ b = b' := by
  obtain ⟨j⟩ := nonempty_pair_tensor_inv P a b
  by_contra h
  have h0 : IsZero (P.functor.obj (single k ω a, mop (single k ω b))) :=
    (IsZero.iff_id_eq_zero _).2 (by
      rw [← e.hom_inv_id, pair_hom_eq_zero P (not_and_or.1 h) e.hom, zero_comp])
  exact id_nonzero (𝟙_ E.carrier) ((IsZero.iff_id_eq_zero _).1 (IsZero.of_iso
    ((tensorRight (P.functor.obj (single k ω a⁻¹, mop (single k ω b⁻¹)))).map_isZero h0) j.symm))

/-- **The second degrees.** If moving a generator by `z` absorbs pairs with different degrees
`(x g, y g)` for different `g`, where `y` is multiplicative, then `y` is an automorphism. -/
theorem exists_mulEquiv_of_fixed_generator {c : FinBimodCat k (vect k) E} {o : c.carrier}
    (hne : 𝟙 o ≠ 0)
    (hc : ∀ b, ∃ a, Nonempty (o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b)) ≅ o) ∧
      ∀ a', a' ≠ a → ∀ e : o ⊙ᵣ P.functor.obj (single k ω a', mop (single k ω b)) ⟶ o, e = 0)
    (z : G) (x y : G → G) (hmul : ∀ g h, y (g * h) = y g * y h)
    (hinj : ∀ g h, x g = x h → y g = y h → g = h)
    (hy : ∀ g, Nonempty (o ⊙ᵣ P.functor.obj (single k ω (z * x g), mop (single k ω (y g))) ≅
      o ⊙ᵣ P.functor.obj (single k ω z, mop (single k ω 1)))) :
    ∃ e : G ≃* G, ∀ g, e g = y g := by
  let pr (x b : G) : E.carrier := P.functor.obj (single k ω x, mop (single k ω b))
  choose a ha ha' using hc
  have uniq : ∀ x b, Nonempty (o ⊙ᵣ pr x b ≅ o) → x = a b := fun x b ⟨i⟩ => by
    by_contra h
    exact hne (by rw [← i.inv_hom_id, ha' b x h i.hom, comp_zero])
  have tens : ∀ x b x' b', Nonempty ((o ⊙ᵣ pr x b) ⊙ᵣ pr x' b' ≅ o ⊙ᵣ pr (x * x') (b' * b)) :=
    fun x b x' b' => ⟨(MonoidalRightAction.actionAssocIso o _ _).symm ≪≫
      (MonoidalRightAction.actionLeft E.carrier o).mapIso (nonempty_pair_tensor P x b x' b').some⟩
  have hay : ∀ g, a (y g) = z * x g * z⁻¹ := fun g => by
    obtain ⟨i⟩ := hy g
    refine (uniq _ _ ⟨?_⟩).symm
    exact (MonoidalRightAction.actionLeft E.carrier o).mapIso (eqToIso (by rw [one_mul])) ≪≫
      (tens (z * x g) (y g) z⁻¹ 1).some.symm ≪≫
        (MonoidalRightAction.actionRight c.carrier _).mapIso i ≪≫ (tens z 1 z⁻¹ 1).some ≪≫
          (MonoidalRightAction.actionLeft E.carrier o).mapIso
            (eqToIso (by rw [mul_inv_cancel, mul_one]) ≪≫ (nonempty_pair_unit_iso P).some) ≪≫ ρᵣ o
  have hy_inj : Function.Injective y := fun g g' h => by
    have h' := congrArg a h
    rw [hay, hay, mul_left_inj, mul_right_inj] at h'
    exact hinj g g' h' h
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' y hmul)
    (Finite.injective_iff_bijective.1 hy_inj), fun g => rfl⟩

variable [PerfectField k] [IsSemisimple (VecG.finTensorCat k ω).carrier] {B₁ : Type u₁}
  [Bicategory.{w₁, v₁} B₁] (R : Dualizable.TCReading k B₁)
  {c : FinBimodCat k (vect k) E} {Q : FinBimodCat k (vect k) (vect k)}
  (cQ : Composite (vectRegular E) P.evaluation Q)
  {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂] {p : Fin 2 → B₂}
  (Φ : HomTransfer ![c, vectRegular E] p) {u : c ⟶ vectRegular E} {u' : vectRegular E ⟶ c}

/-- **The selection by pairs.** As at a cap, but of the loops indexed by `g` only known to compose
as the elements of `G` and to have different classes for different elements: exactly one
invertible endomorphism of `c` has a non-zero transformation into `u ≫ u'` fixed by all the
actions carried back, and these span the endomorphisms of `u ≫ u'`. -/
theorem exists_selected_pair_loops [Fintype G] (hG : (Fintype.card G : k) ≠ 0)
    (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hC : ∀ S : (VecG.finTensorCat k ω).carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (adj : R.one c ⊣ R.one P.evaluation) (adj' : R.one P.evaluation ⊣ R.one c)
    {τ : FinBimodCat.regular (vect k) ⟶ Q}
    (ht : adj.unit ≫ R.two u ▷ R.one P.evaluation =
      (R.unit _).inv ≫ R.two τ ≫ (R.comp cQ).inv)
    [Simple (τ.toFunctor.obj (𝟙_ (vect k).carrier))]
    {L : Q ⟶ FinBimodCat.regular (vect k)}
    (hu : R.two u' ▷ R.one P.evaluation ≫ adj'.counit =
      (R.comp cQ).hom ≫ R.two L ≫ (R.unit _).hom) (z : G)
    (hz : finrank k ((show FGModuleCat.{0} k from
      L.toFunctor.obj ((unitTensor cQ).obj (single k ω z)))) = 1)
    (hz' : ∀ g : G, g ≠ z → finrank k ((show FGModuleCat.{0} k from
      L.toFunctor.obj ((unitTensor cQ).obj (single k ω g)))) = 0)
    {β : p 0 ⟶ p 1} {ε : p 1 ⟶ p 0} {t : G → (p 1 ⟶ p 1)}
    (eu : (Φ.equiv 0 1).functor.obj u ≅ β) (eu' : (Φ.equiv 1 0).functor.obj u' ≅ ε)
    (hcomp : ∀ g g', Nonempty (t g ≫ t g' ≅ t (g * g'))) (hid : Nonempty (t 1 ≅ 𝟙 (p 1)))
    (hinj : ∀ g g', Nonempty (t g ≅ t g') → g = g')
    (φ : ∀ g, β ≫ t g ⟶ β) (ψ : ∀ g, ε ⟶ t g ≫ ε) [∀ g, IsIso (φ g)] [∀ g, IsIso (ψ g)]
    (hmul : ∀ g g', (β ◁ ψ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ ε) ≫
        (β ◁ ψ g' ≫ (Bicategory.associator _ _ _).inv ≫ φ g' ▷ ε) =
      β ◁ ψ (g * g') ≫ (Bicategory.associator _ _ _).inv ≫ φ (g * g') ▷ ε) :
    ∃ A : G → (u ≫ u' ⟶ u ≫ u'),
      (∀ g, (Φ.equiv 0 0).functor.map (A g) =
        ((Φ.compIso (i := 0) (j := 1) (l := 0) u u').inv ≫
          eu.hom ▷ (Φ.equiv 1 0).functor.obj u' ≫ β ◁ eu'.hom) ≫
          (β ◁ ψ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ ε) ≫
            β ◁ eu'.inv ≫ eu.inv ▷ (Φ.equiv 1 0).functor.obj u' ≫
              (Φ.compIso (i := 0) (j := 1) (l := 0) u u').hom) ∧
      (∀ χ : u ≫ u' ⟶ u ≫ u', ∃ r : G → k, χ = ∑ g, r g • A g) ∧
      ∃ (j j' : c ⟶ c) (σ : j ⟶ u ≫ u'), Nonempty (j ≫ j' ≅ 𝟙 c) ∧
        Nonempty (j' ≫ j ≅ 𝟙 c) ∧ σ ≠ 0 ∧ (∀ g, σ ≫ A g = σ) ∧
        ∀ (i : c ⟶ c) (τ : i ⟶ u ≫ u'), (∀ g, τ ≫ A g = τ) → ∃ ρ : i ⟶ j, ρ ≫ σ = τ := by
  have : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  obtain ⟨hcs, o, hgen, hne, hend, hc⟩ := exists_generator_of_adjunction P R hE hs hC adj
  obtain ⟨z', ⟨ez⟩⟩ := exists_obj_unit_iso_of_simple_class P R
    (fun b => (hc b).imp fun _ h => h.1) hgen cQ adj' hu z hz hz'
  have := simple_unit_product P hC
  let f (g : G) : vectRegular E ⟶ vectRegular E := (Φ.equiv 1 1).inverse.obj (t g)
  let θ (g : G) : (Φ.equiv 1 1).functor.obj (f g) ≅ t g := (Φ.equiv 1 1).counitIso.app (t g)
  have hff : ∀ g g', Nonempty (f g ≫ f g' ≅ f (g * g')) := fun g g' =>
    ⟨(Φ.equiv 1 1).functor.preimageIso ((Φ.compIso (i := 1) (j := 1) (l := 1) (f g) (f g')).symm ≪≫
      Bicategory.whiskerRightIso (θ g) _ ≪≫ Bicategory.whiskerLeftIso _ (θ g') ≪≫
        (hcomp g g').some ≪≫ (θ (g * g')).symm)⟩
  let F (g : G) : E.carrier := (f g).toFunctor.obj (𝟙_ E.carrier)
  obtain ⟨f₁⟩ : Nonempty (F 1 ≅ 𝟙_ E.carrier) :=
    (nonempty_iso_iff_obj_unit (f := f 1) (g := 𝟙 (vectRegular E))).1
      ⟨(Φ.equiv 1 1).functor.preimageIso (θ 1 ≪≫ hid.some ≪≫ Φ.idIso 1)⟩
  have hmulf : ∀ g g', Nonempty (F g' ⊗ F g ≅ F (g * g')) := fun g g' => by
    obtain ⟨i⟩ := (nonempty_iso_iff_obj_unit (f := f g ≫ f g') (g := f (g * g'))).1 (hff g g')
    obtain ⟨j⟩ := nonempty_comp_obj_unit_iso (f g) (f g')
    exact ⟨j.symm ≪≫ i⟩
  have hpair : ∀ g, ∃ x y,
      Nonempty (F g ≅ P.functor.obj (single k ω x, mop (single k ω y))) := fun g =>
    exists_pair_of_tensor_iso_unit P
      ((hmulf g⁻¹ g).some ≪≫ eqToIso (congrArg F (inv_mul_cancel g)) ≪≫ f₁)
      ((hmulf g g⁻¹).some ≪≫ eqToIso (congrArg F (mul_inv_cancel g)) ≪≫ f₁)
  choose x y hy using hpair
  have hyhom : ∀ g g', y (g * g') = y g * y g' := fun g g' => by
    obtain ⟨i⟩ := nonempty_pair_tensor P (x g') (y g') (x g) (y g)
    exact (eq_of_iso_pair P ((hy (g * g')).some.symm ≪≫ (hmulf g g').some.symm ≪≫
      ((hy g').some ⊗ᵢ (hy g).some) ≪≫ i)).2
  have hxy : ∀ g g', x g = x g' → y g = y g' → g = g' := fun g g' hx hy' => by
    obtain ⟨i⟩ := (nonempty_iso_iff_obj_unit (f := f g) (g := f g')).2
      ⟨(hy g).some ≪≫ eqToIso (by rw [hx, hy']) ≪≫ (hy g').some.symm⟩
    exact hinj g g' ⟨(θ g).symm ≪≫ (Φ.equiv 1 1).functor.mapIso i ≪≫ θ g'⟩
  have hfix : ∀ g, Nonempty (o ⊙ᵣ P.functor.obj (single k ω (z' * x g), mop (single k ω (y g))) ≅
      o ⊙ᵣ P.functor.obj (single k ω z', mop (single k ω 1))) := fun g => by
    let i : u' ≅ f g ≫ u' := (Φ.equiv 1 0).functor.preimageIso (eu' ≪≫ asIso (ψ g) ≪≫
      Bicategory.whiskerLeftIso (t g) eu'.symm ≪≫ Bicategory.whiskerRightIso (θ g).symm _ ≪≫
        Φ.compIso (i := 1) (j := 1) (l := 0) (f g) u')
    obtain ⟨iu⟩ := (nonempty_iso_iff_obj_unit (f := u') (g := f g ≫ u')).1 ⟨i⟩
    exact ⟨((MonoidalRightAction.actionLeft E.carrier o).mapIso
        ((nonempty_pair_tensor P z' 1 (x g) (y g)).some ≪≫ eqToIso (by rw [mul_one])).symm ≪≫
      MonoidalRightAction.actionAssocIso o _ _ ≪≫
        (MonoidalRightAction.actionRight c.carrier _).mapIso ez.symm ≪≫
          (MonoidalRightAction.actionLeft E.carrier _).mapIso (hy g).some.symm ≪≫
            (nonempty_comp_obj_unit_iso (f g) u').some.symm ≪≫ iu.symm ≪≫ ez)⟩
  obtain ⟨e, he⟩ := exists_mulEquiv_of_fixed_generator P hne hc z' x y hyhom hxy hfix
  obtain ⟨A, hA, hspan, j, j', σ, hj, hj', hσ, hfixed, huniq⟩ :=
    exists_selected_cap_loops P R cQ Φ hG hE hs hC adj adj' ht hu z hz hz' (f := fun b => f (e.symm b)) (fun b => x (e.symm b))
    (fun b => (hy (e.symm b)).some ≪≫ eqToIso (by rw [← he, e.apply_symm_apply]))
    eu eu' (fun b => θ (e.symm b)) (fun b => φ (e.symm b)) (fun b => ψ (e.symm b))
    (fun b b' => by rw [map_mul]; exact hmul _ _)
  refine ⟨fun g => A (e g), fun g => ?_, fun χ => ?_, j, j', σ, hj, hj', hσ, fun g => hfixed _,
    fun i τ h => huniq i τ fun b => ?_⟩
  · have := hA (e g)
    rwa [e.symm_apply_apply] at this
  · obtain ⟨r, hr⟩ := hspan χ
    exact ⟨fun g => r (e g),
      hr.trans (Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl).symm⟩
  · rw [← e.apply_symm_apply b]
    exact h _

end FusionFieldTheory.Boundary
