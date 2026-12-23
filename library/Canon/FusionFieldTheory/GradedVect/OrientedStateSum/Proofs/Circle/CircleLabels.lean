/-
The labels of circles with a holonomy at the regular boundary.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedPairLoops
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedWitness
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms

/-!
# The labels of circles with a holonomy

Let halves `u`, `u'` of a circle at the regular boundary of `Vec_G^ω` have the classes of those of
a cap with trivial zigzag, and let an invertible `j` have a non-zero transformation `σ` into
`u ≫ u'`. Every transformation from `j` into `u ≫ u'` factors through `σ`, and none but zero goes
from `j` into the circle with the translation by `(g, 1)` in the middle when `g ≠ 1`.

## Main results

* `FusionFieldTheory.Boundary.exists_translation_conj`: a translation by `(g, 1)` read along
  another isomorphism with the regular boundary is one by `(g', 1)`.
* `FusionFieldTheory.Boundary.exists_circle_label_hom`: **the morphisms into the circle labels.**
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat TensorCat.FinBimodCat
  TensorCat.VecG MonoidalOpposite
open scoped Bicategory CategoryTheory.MonoidalCategory.MonoidalRightAction

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

variable {k : Type} [Field k] [PerfectField k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} [IsSemisimple (VecG.finTensorCat k ω).carrier]
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] (R : Dualizable.TCReading k B₁)
  {c : FinBimodCat k (vect k) E} {Q : FinBimodCat k (vect k) (vect k)}
  (cQ : Composite (vectRegular E) P.evaluation Q) {u : c ⟶ vectRegular E}
  {u' : vectRegular E ⟶ c}

omit [PerfectField k] in
/-- An object moved by an invertible object to one with scalar endomorphisms has scalar ones. -/
theorem exists_eq_smul_id_of_moved {o X : c.carrier} {a a' : E.carrier} (i : a ⊗ a' ≅ 𝟙_ E.carrier)
    (m : X ⊙ᵣ a ≅ o) (hend : ∀ e : o ⟶ o, ∃ r : k, e = r • 𝟙 o) (e : X ⟶ X) :
    ∃ r : k, e = r • 𝟙 X := by
  let T := MonoidalRightAction.actionRight c.carrier a
  let j₀ : T.obj X ≅ o := m
  obtain ⟨r, hr⟩ := hend (j₀.inv ≫ T.map e ≫ j₀.hom)
  refine ⟨r, eq_of_actionHomLeft_eq i ?_⟩
  have : T.Linear k := (c.rightAction_bilinear.1 _).2.1
  change T.map e = T.map (r • 𝟙 _)
  rw [T.map_smul, T.map_id, ← cancel_epi j₀.inv, ← cancel_mono j₀.hom, Category.assoc,
    Category.assoc, hr, Linear.smul_comp, Linear.comp_smul, ← j₀.inv_hom_id]
  exact congrArg (r • ·) (congrArg (j₀.inv ≫ ·) (Category.id_comp _)).symm

omit [PerfectField k] in
/-- Transposes of proportional values at the unit are proportional. -/
theorem eq_smul_of_transpose {l : vectRegular E ⟶ c} (adj : Bicategory.Adjunction l u)
    {X : vectRegular E ⟶ c} {j : c ⟶ c} (x y : u ≫ X ⟶ j) (a : k)
    (h : (adj.homEquiv₁.symm y).1.app (𝟙_ E.carrier) =
      a • (adj.homEquiv₁.symm x).1.app (𝟙_ E.carrier)) : y = a • x := by
  have e : adj.homEquiv₁.symm y = a • adj.homEquiv₁.symm x :=
    (existsUnique_hom_of_obj_unit _).unique h rfl
  refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun Z => ?_))
  rw [← adj.homEquiv₁.apply_symm_apply y, ← adj.homEquiv₁.apply_symm_apply x, e,
    Bicategory.Adjunction.homEquiv₁_apply, Bicategory.Adjunction.homEquiv₁_apply]
  exact Linear.smul_comp _ _ _ _ _ _

include P in
omit [IsSemisimple (VecG.finTensorCat k ω).carrier] [PerfectField k] in
/-- **The holonomy in another frame.** A translation by `(g, 1)` read along one isomorphism of a
cell with the regular boundary is, along another, a translation by a conjugate `(g', 1)`. -/
theorem exists_translation_conj [IsSemisimple E.carrier] [Simple (𝟙_ E.carrier)]
    {X : R.pt (vect k) ⟶ R.pt E} (i₀ i : X ≅ R.one (vectRegular E)) (g : G)
    {h : vectRegular E ⟶ vectRegular E}
    (eh : Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅
      P.functor.obj (single k ω g, mop (single k ω 1)))) :
    ∃ (h' : vectRegular E ⟶ vectRegular E) (g' : G),
      i₀.hom ≫ R.two h ≫ i₀.inv = i.hom ≫ R.two h' ≫ i.inv ∧
      Nonempty (h'.toFunctor.obj (𝟙_ E.carrier) ≅
        P.functor.obj (single k ω g', mop (single k ω 1))) ∧ (g' = 1 ↔ g = 1) := by
  obtain ⟨T, hT⟩ := R.exists_two (i.inv ≫ i₀.hom)
  have : IsIso (R.two T) := hT ▸ inferInstance
  obtain ⟨T', ⟨a⟩, ⟨b⟩⟩ := (R.isIso_two_iff T).1 this
  have ha : i₀.hom = i.hom ≫ R.two T := by rw [hT, Iso.hom_inv_id_assoc]
  have hT' : R.two T' = inv (R.two T) := IsIso.eq_inv_of_hom_inv_id (by
    rw [← R.two_comp, R.two_eq_iff.2 ⟨a⟩, R.two_id])
  have hb : i₀.inv = R.two T' ≫ i.inv := by
    rw [← cancel_epi i₀.hom, Iso.hom_inv_id, ha, hT']
    simp
  refine ⟨T ≫ h ≫ T', ?_⟩
  obtain ⟨eh⟩ := eh
  obtain ⟨ca⟩ := nonempty_comp_obj_unit_iso T T'
  obtain ⟨cb⟩ := nonempty_comp_obj_unit_iso T' T
  let one (f : vectRegular E ⟶ vectRegular E) : E.carrier := f.toFunctor.obj (𝟙_ E.carrier)
  obtain ⟨i₁⟩ := nonempty_iso_iff_obj_unit.1 ⟨a⟩
  obtain ⟨i₂⟩ := nonempty_iso_iff_obj_unit.1 ⟨b⟩
  obtain ⟨x, y, ⟨eT⟩⟩ := exists_pair_of_tensor_iso_unit P
    (e := one T) (e' := one T') (cb.symm ≪≫ i₂) (ca.symm ≪≫ i₁)
  obtain ⟨x', y', ⟨eT'⟩⟩ := exists_pair_of_tensor_iso_unit P
    (e := one T') (e' := one T) (ca.symm ≪≫ i₁) (cb.symm ≪≫ i₂)
  obtain ⟨p₀⟩ := nonempty_pair_tensor P x' y' x y
  obtain ⟨l₁⟩ := nonempty_unit_iso_single (k := k) (G := G) (ω := ω)
  let u₀ : 𝟙_ E.carrier ≅ P.functor.obj (single k ω 1, mop (single k ω 1)) :=
    Functor.Monoidal.εIso P.functor ≪≫ P.functor.mapIso (l₁.prod l₁.mop)
  obtain ⟨hx, hy⟩ := eq_of_iso_pair P
    (p₀.symm ≪≫ (eT'.symm ⊗ᵢ eT.symm) ≪≫ ca.symm ≪≫ i₁ ≪≫ u₀)
  obtain ⟨c₀⟩ := nonempty_comp_obj_unit_iso T (h ≫ T')
  obtain ⟨c₁⟩ := nonempty_comp_obj_unit_iso h T'
  obtain ⟨p₁⟩ := nonempty_pair_tensor P x' y' g 1
  obtain ⟨p₂⟩ := nonempty_pair_tensor P (x' * g) y' x y
  refine ⟨x' * g * x, by rw [R.two_comp, R.two_comp, ha, hb]; simp, ⟨?_⟩, ?_⟩
  · let q : one (h ≫ T') ≅ P.functor.obj (single k ω (x' * g), mop (single k ω y')) :=
      c₁ ≪≫ MonoidalCategory.tensorIso (C := E.carrier) eT' eh ≪≫ p₁ ≪≫
        eqToIso (by rw [one_mul])
    exact c₀ ≪≫ MonoidalCategory.tensorIso (C := E.carrier) q eT ≪≫ p₂ ≪≫
      eqToIso (by rw [hy])
  · have hx' : x' = x⁻¹ := eq_inv_of_mul_eq_one_left hx
    subst hx'
    exact ⟨fun h => by simpa [mul_assoc] using congrArg (fun t => x * t * x⁻¹) h,
      fun h => by simp [h]⟩

/-- **The morphisms into the circle labels.** For halves of simple class, respectively of class
one at one line, an invertible `j` with a non-zero `σ : j ⟶ u ≫ u'` has all transformations into
`u ≫ u'` factor through `σ`, those back are multiples of a retraction of `σ`, and none but zero
go either way between `j` and `u ≫ h ≫ u'`, `h` translating by `(g, 1)`, `g ≠ 1`. -/
theorem exists_circle_label_hom (hE : IsSeparable k E.carrier)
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
    {j j' : c ⟶ c} (hj : Nonempty (j ≫ j' ≅ 𝟙 c)) (hj' : Nonempty (j' ≫ j ≅ 𝟙 c))
    {σ : j ⟶ u ≫ u'} (hσ : σ ≠ 0) :
    (∀ v : j ⟶ u ≫ u', ∃ ρ : j ⟶ j, ρ ≫ σ = v) ∧
      (∃ r : u ≫ u' ⟶ j, σ ≫ r = 𝟙 j ∧
        ∀ v : u ≫ u' ⟶ j, ∃ a : k, v = a • r) ∧
      ∀ (g : G) (h : vectRegular E ⟶ vectRegular E),
        Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅
          P.functor.obj (single k ω g, mop (single k ω 1))) →
        g ≠ 1 → (∀ v : j ⟶ u ≫ h ≫ u', v = 0) ∧ ∀ v : u ≫ h ≫ u' ⟶ j, v = 0 := by
  have : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  obtain ⟨hcs, o, hgen, hne, hend, hc⟩ := exists_generator_of_adjunction P R hE hs hC adj
  have hc' : ∀ b, ∃ a,
      Nonempty (o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b)) ≅ o) :=
    fun b => (hc b).imp fun _ h => h.1
  have : HasFiniteBiproducts c.carrier := by
    obtain ⟨ab, hab⟩ := c.isFiniteAbelian.abelian
    have key : ∀ (Q : Preadditive c.carrier), ab.toPreadditive = Q →
        letI := Q; HasFiniteBiproducts c.carrier := fun Q hQ => by
      subst hQ
      exact @Abelian.hasFiniteBiproducts _ _ ab
    exact key _ hab
  have : HasKernels c.carrier := by
    obtain ⟨ab, hab⟩ := c.isFiniteAbelian.abelian
    have key : ∀ (P : Preadditive c.carrier), ab.toPreadditive = P →
        letI := P; HasKernels c.carrier := fun P h => by subst h; exact @Abelian.has_kernels _ _ ab
    exact key _ hab
  obtain ⟨L₀, x, ⟨adjL⟩, ⟨eL⟩⟩ := exists_leftAdjoint_of_simple_class P R hc' hgen cQ adj ht
  obtain ⟨y, ⟨ey⟩⟩ := exists_obj_unit_iso_of_simple_class P R hc' hgen cQ adj' hu z hz hz'
  obtain ⟨F, _, _, hF⟩ := exists_lineFunctor P hgen hne hend hc
  let pr (a : G) : E.carrier := P.functor.obj (single k ω a, mop (single k ω 1))
  have : ∀ a, Simple (o ⊙ᵣ pr a) := fun a => simple_generator_pair P F hF hc a 1
  have : Simple (L₀.toFunctor.obj (𝟙_ E.carrier)) := Simple.of_iso eL
  have hS : Simple ((L₀ ≫ j).toFunctor.obj (𝟙_ E.carrier)) :=
    simple_obj_of_inverse j j' hj hj' (L₀.toFunctor.obj (𝟙_ E.carrier))
  have hmove : ∀ a b, Nonempty ((o ⊙ᵣ pr a) ⊙ᵣ pr b ≅ o ⊙ᵣ pr (a * b)) := fun a b =>
    ⟨(MonoidalRightAction.actionAssocIso o _ _).symm ≪≫
      (MonoidalRightAction.actionLeft E.carrier o).mapIso
        ((nonempty_pair_tensor P a 1 b 1).some ≪≫ eqToIso (by rw [one_mul]))⟩
  have hinv : ∀ a, Nonempty (pr a ⊗ pr a⁻¹ ≅ 𝟙_ E.carrier) := fun a =>
    ⟨eqToIso (by simp only [pr, inv_one]) ≪≫ (nonempty_pair_tensor_inv P a 1).some⟩
  have hback : ∀ a, Nonempty ((o ⊙ᵣ pr a) ⊙ᵣ pr a⁻¹ ≅ o) := fun a =>
    ⟨(MonoidalRightAction.actionAssocIso o _ _).symm ≪≫
      (MonoidalRightAction.actionLeft E.carrier o).mapIso (hinv a).some ≪≫ ρᵣ o⟩
  -- maps from the value of a translated half to that of the invertible one
  have hval : ∀ (g : G) (h : vectRegular E ⟶ vectRegular E),
      Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅ pr g) →
      Nonempty ((h ≫ u').toFunctor.obj (𝟙_ E.carrier) ≅ o ⊙ᵣ pr (y * g)) := fun g h ⟨eh⟩ =>
    ⟨(nonempty_comp_obj_unit_iso h u').some ≪≫
      (MonoidalRightAction.actionLeft E.carrier _).mapIso eh ≪≫
        (MonoidalRightAction.actionRight c.carrier _).mapIso ey ≪≫ (hmove y g).some⟩
  have hret : ∀ {X : vectRegular E ⟶ c} (v : u ≫ X ⟶ j),
      (∀ f : X.toFunctor.obj (𝟙_ E.carrier) ⟶ (L₀ ≫ j).toFunctor.obj (𝟙_ E.carrier), f = 0) →
        v = 0 := fun {X} v hX => adjL.homEquiv₁.symm.injective
      ((existsUnique_hom_of_obj_unit 0).unique (hX _) (hX _))
  have hzero : ∀ {X : vectRegular E ⟶ c} (v : j ⟶ u ≫ X),
      (∀ f : X.toFunctor.obj (𝟙_ E.carrier) ⟶ (L₀ ≫ j).toFunctor.obj (𝟙_ E.carrier), f = 0) →
        v = 0 := fun {X} v hX => by
    by_contra hv
    have := isSplitMono_of_ne_zero R P hE hs hC adj hj hj' hv
    refine hv ?_
    rw [← Category.id_comp v, ← IsSplitMono.id v, hret (retraction v) hX, comp_zero, zero_comp]
  obtain ⟨f₁, hf₁⟩ : ∃ f : u'.toFunctor.obj (𝟙_ E.carrier) ⟶
      (L₀ ≫ j).toFunctor.obj (𝟙_ E.carrier), f ≠ 0 := by
    by_contra! hX
    exact hσ (hzero σ hX)
  have : Simple (u'.toFunctor.obj (𝟙_ E.carrier)) := Simple.of_iso ey
  have := isIso_of_hom_simple hf₁
  have hscal : ∀ e : u'.toFunctor.obj (𝟙_ E.carrier) ⟶ u'.toFunctor.obj (𝟙_ E.carrier),
      ∃ a : k, e = a • 𝟙 _ :=
    exists_eq_smul_id_of_moved (hinv y⁻¹).some
      ((MonoidalRightAction.actionRight c.carrier _).mapIso ey ≪≫ (hback y).some) hend
  have := isSplitMono_of_ne_zero R P hE hs hC adj hj hj' hσ
  let r₁ := (adjL.homEquiv₁.symm (retraction σ)).1.app (𝟙_ E.carrier)
  obtain ⟨a, ha⟩ := hscal (r₁ ≫ inv f₁)
  have h₁ : r₁ = a • f₁ := by
    rw [← Category.comp_id r₁, ← IsIso.inv_hom_id f₁, reassoc_of% ha, Linear.smul_comp,
      Category.id_comp]
  have ha₀ : a ≠ 0 := fun h0 => by
    have hr : retraction σ = 0 := (eq_smul_of_transpose adjL (retraction σ) (retraction σ) 0
      (show r₁ = (0 : k) • r₁ by rw [h₁, h0, zero_smul, smul_zero])).trans (zero_smul k _)
    exact hσ (by rw [← Category.id_comp σ, ← IsSplitMono.id σ, hr, comp_zero, zero_comp])
  have hline : ∀ v : u ≫ u' ⟶ j, ∃ b : k, v = b • retraction σ :=
    fun v => by
      let r₂ := (adjL.homEquiv₁.symm v).1.app (𝟙_ E.carrier)
      obtain ⟨b, hb⟩ := hscal (r₂ ≫ inv f₁)
      have h₂ : r₂ = b • f₁ := by
        rw [← Category.comp_id r₂, ← IsIso.inv_hom_id f₁, reassoc_of% hb, Linear.smul_comp,
          Category.id_comp]
      exact ⟨b * a⁻¹, eq_smul_of_transpose adjL (retraction σ) v (b * a⁻¹)
        (show r₂ = (b * a⁻¹) • r₁ by rw [h₁, h₂, smul_smul, mul_assoc, inv_mul_cancel₀ ha₀,
          mul_one])⟩
  refine ⟨fun v => ⟨v ≫ retraction σ, ?_⟩, ⟨retraction σ, IsSplitMono.id σ, hline⟩,
    fun g h eh hg => ?_⟩
  · by_contra hv
    let w := v - (v ≫ retraction σ) ≫ σ
    have hw : w ≫ retraction σ = 0 := by simp [w]
    have hw₀ : w ≠ 0 := fun h0 => hv (sub_eq_zero.1 h0).symm
    have := isSplitMono_of_ne_zero R P hE hs hC adj hj hj' hw₀
    obtain ⟨b, hb⟩ := hline (retraction w)
    refine hw₀ ?_
    have hid : (𝟙 j : j ⟶ j) = 0 := by
      rw [← IsSplitMono.id w, hb]
      exact BimoduleFunctor.hom_ext (NatTrans.ext (funext fun Z => by
        refine (Linear.comp_smul _ _ _ (w.1.app Z) b ((retraction σ).1.app Z)).trans ?_
        rw [show w.1.app Z ≫ (retraction σ).1.app Z = 0 from congrArg (fun t => t.1.app Z) hw,
          smul_zero]
        rfl))
    rw [← Category.id_comp w, hid, zero_comp]
  · suffices hX : ∀ f : (h ≫ u').toFunctor.obj (𝟙_ E.carrier) ⟶
        (L₀ ≫ j).toFunctor.obj (𝟙_ E.carrier), f = 0 from
      ⟨fun v => hzero v hX, fun v => hret v hX⟩
    intro f
    obtain ⟨i⟩ := hval g h eh
    have := Simple.of_iso i
    by_contra hf
    have := isIso_of_hom_simple hf
    have e : o ⊙ᵣ pr (y * g) ≅ o ⊙ᵣ pr y :=
      i.symm ≪≫ asIso f ≪≫ (asIso f₁).symm ≪≫ ey
    obtain ⟨m⟩ := hmove (y * g) y⁻¹
    have e₁ : o ⊙ᵣ pr (y * g * y⁻¹) ≅ o :=
      m.symm ≪≫ (MonoidalRightAction.actionRight c.carrier _).mapIso e ≪≫ (hback y).some
    obtain ⟨a, -, huniq⟩ := hc 1
    have h1 : ∀ b, (o ⊙ᵣ pr b ≅ o) → b = a := fun b ib => by
      by_contra hb
      exact hne (by rw [← ib.inv_hom_id, huniq b hb ib.hom, comp_zero])
    have h11 : o ⊙ᵣ pr 1 ≅ o := (hmove 1 1⁻¹).some.symm ≪≫ (hback 1).some |>
      ((MonoidalRightAction.actionLeft E.carrier o).mapIso (eqToIso (by simp)) ≪≫ ·)
    exact hg (conj_eq_one_iff.1 ((h1 _ e₁).trans (h1 _ h11).symm))

end FusionFieldTheory.Boundary
