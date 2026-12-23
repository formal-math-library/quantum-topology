/-
Tests of nondegeneracy: 2-vector spaces, with and without degrees, and Drinfeld centres.
-/
import Canon.HigherFusion.FusionTwo.Nondegenerate
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Existence
import Canon.Lemmas.HigherFusion.CentreNondegenerate.Nondegenerate
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectCentre
import Canon.Lemmas.Supplements.FusionTwo.CentreUnitGraded
import Canon.Lemmas.Supplements.FusionTwo.InclusionUnique
import Canon.Lemmas.Supplements.FusionTwo.Nondegenerate
import Canon.Lemmas.FurtherNotions.FusionTwo.GaugeTheory
import Mathlib.Data.ZMod.Basic

namespace HigherFusion.NondegenerateSanity

open CategoryTheory Bicategory GradedTwoVect

universe u v

/-- Example: `2Vect` over any algebraically closed field, braided by the exchange of summands, is
nondegenerate. -/
theorem isNondegenerate_twoVect (k : Type u) [Field k] [IsAlgClosed k] :
    IsNondegenerate k (GradedTwoVect.braided k PUnit.{1}) :=
  isNondegenerate_iff_exists_line.2 ⟨monoidal_isLinear _ _, forgetCentre, _,
    forgetCentre_isLinearBiequivalence, Supplements.isUnitObject_gradedTwoVect k PUnit.{1},
    ⟨show Unique Unit from inferInstance⟩⟩

/-- Example: `2Vect` over the complex numbers is nondegenerate. -/
theorem isNondegenerate_twoVect_complex :
    IsNondegenerate ℂ (GradedTwoVect.braided ℂ PUnit.{1}) :=
  isNondegenerate_twoVect ℂ

/-- Non-example, and the examples in coordinates: in the braided `2Vect_G` of an abelian group `G`
the product of two families of lines has a line for every pair, in the product of the degrees, and
the braiding exchanges the members of a pair.  It is degenerate if `G` has two elements or more, as
the lines of all degrees lie in its centre. -/
theorem not_isNondegenerate_of_ne {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [CommGroup G]
    {g h : G} (hgh : g ≠ h) :
    (∀ A B : GradedTwoVect k G, (untwisted k G).tensorObj A B =
      { ι := A.ι × B.ι, deg := fun p => A.deg p.1 * B.deg p.2 }) ∧
    (∀ A B : GradedTwoVect k G, (GradedTwoVect.braided k G).braiding.bApp A B =
      { basis := A.ι × B.ι, src := id, tgt := Prod.swap, deg_tgt := fun _ => mul_comm _ _ }) ∧
    ¬ IsNondegenerate k (GradedTwoVect.braided k G) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun h =>
    have ⟨_, F, _, hF, _⟩ := isNondegenerate_iff_exists_line.1 h
    not_areLinearlyBiequivalent_centre hgh ⟨F, hF⟩⟩

/-- Non-example: `2Vect_{ℤ/2}` over the complex numbers is degenerate. -/
theorem not_isNondegenerate_zmod_two :
    ¬ IsNondegenerate ℂ (GradedTwoVect.braided ℂ (Multiplicative (ZMod 2))) :=
  (not_isNondegenerate_of_ne (g := Multiplicative.ofAdd 0) (h := Multiplicative.ofAdd 1)
    (by decide)).2.2

/-- The inclusion at the unit is an equivalence, whichever is chosen: in a nondegenerate 2-category
every linear 2-functor from `2Vect` to the centre that carries the line to the unit object is an
equivalence. -/
theorem isLinearBiequivalence_inclusion {k : Type u} [Field k] [IsAlgClosed k] {B : Type*}
    [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {MB : MonoidalBicategory B} {Br : BraidedMonoidalBicategory MB.toTensorAssociator
      MB.pentagonator MB.associahedron MB.tensorUnit MB.twoUnitors}
    (h : IsNondegenerate k Br) {J : GradedTwoVect k PUnit.{1} ⥤ᵖ SyllepticCentre Br}
    (hJ : J.IsLinear k) {u : SyllepticCentre Br} (hu : Supplements.SyllepticCentre.IsUnitObject u)
    (e : Bicategory.Equivalence (J.obj (unitObj k PUnit.{1})) u) : IsLinearBiequivalence k J := by
  obtain ⟨hB, I, v, hI, hv, ⟨i⟩⟩ := h
  obtain rfl := hv.eq hu
  have := hB.toLocallyLinear
  have := Supplements.locallyLinear_syllepticCentre (k := k) (Br := Br)
  obtain ⟨_, ⟨η⟩, ⟨ε⟩⟩ := Bicategory.IsEquivalence.comp
    (⟨i.inv, ⟨i.unit⟩, ⟨i.counit⟩⟩ : Bicategory.IsEquivalence i.hom)
    (⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩ : Bicategory.IsEquivalence e.inv)
  obtain ⟨E⟩ := Supplements.nonempty_equivalence_of_isLinearBiequivalence hI hJ
    (Bicategory.Equivalence.mkOfAdjointifyCounit η ε)
  exact ⟨hJ, (isBiequivalence_of_equivalence E hI.isEquivalence.isBiequivalence).isEquivalence⟩

/-- Nondegeneracy may be read in the other direction: the 2-category is linear and some linear
equivalence from its centre to `2Vect` carries the unit to a line. -/
theorem isNondegenerate_iff_line {k : Type u} [Field k] [IsAlgClosed k] {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {MB : MonoidalBicategory B}
    {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors} :
    IsNondegenerate k Br ↔ MB.IsLinear k ∧
      ∃ (F : SyllepticCentre Br ⥤ᵖ GradedTwoVect k PUnit.{1}) (u : SyllepticCentre Br),
        IsLinearBiequivalence k F ∧ Supplements.SyllepticCentre.IsUnitObject u ∧
          Nonempty (Unique (F.obj u).ι) :=
  isNondegenerate_iff_exists_line

/-- In a nondegenerate 2-category two objects of the centre with non-zero identities are joined
by a non-zero 1-morphism of the centre. -/
theorem exists_not_isZero_hom {k : Type u} [Field k] [IsAlgClosed k] {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {MB : MonoidalBicategory B}
    {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors}
    (h : IsNondegenerate k Br) {x y : SyllepticCentre Br} (hx : ¬Limits.IsZero (𝟙 x))
    (hy : ¬Limits.IsZero (𝟙 y)) : ∃ f : x ⟶ y, ¬Limits.IsZero f := by
  by_contra hf
  push Not at hf
  obtain ⟨-, F, -, hF, -⟩ := isNondegenerate_iff_exists_line.1 h
  exact not_areLinearlyBiequivalent_of_forall_isZero hx hy hf ⟨F, hF⟩

/-- A non-zero functor with scalar endomorphisms has one basis vector. -/
theorem existsUnique_basis {k : Type u} [Field k] {H : Type v} {X Y : GradedTwoVect k H}
    (f : X ⟶ Y) (h : ∀ η : f ⟶ f, ∃ c : k, η = c • 𝟙 f) (h0 : ¬Limits.IsZero f) :
    ∃ b : f.basis, ∀ d, d = b := by
  classical
  obtain ⟨b⟩ : Nonempty f.basis := by
    by_contra hn
    exact h0 ((Limits.IsZero.iff_id_eq_zero _).2 (hom₂_ext fun b => (hn ⟨b⟩).elim))
  refine ⟨b, fun d => ?_⟩
  by_contra hd
  let η : f ⟶ f := ⟨fun p q => if p = b ∧ q = b then 1 else 0, fun p q hpq => if_neg fun e =>
    hpq ⟨by rw [e.1, e.2], by rw [e.1, e.2]⟩⟩
  obtain ⟨c, hc⟩ := h η
  have h₁ : η.mat b b = c * 1 := by rw [hc, smul_mat, id_mat, if_pos rfl]
  have h₂ : η.mat d d = c * 1 := by rw [hc, smul_mat, id_mat, if_pos rfl]
  rw [show η.mat b b = 1 from if_pos ⟨rfl, rfl⟩, mul_one] at h₁
  rw [show η.mat d d = 0 from if_neg fun e => hd e.1, mul_one] at h₂
  exact one_ne_zero (h₁.trans h₂.symm)

/-- A linear equivalence with `2Vect` sends an object with scalar endomorphisms of its identity,
such as the unit of a fusion 2-category, to a line. -/
theorem nonempty_unique_summand {k : Type u} [Field k] {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {F : B ⥤ᵖ GradedTwoVect k PUnit.{1}} (hF : IsLinearBiequivalence k F) {x : B}
    (hx : ∀ η : 𝟙 x ⟶ 𝟙 x, ∃ c : k, η = c • 𝟙 (𝟙 x)) (hx0 : ¬Limits.IsZero (𝟙 x)) :
    Nonempty (Unique (F.obj x).ι) := by
  obtain ⟨hl, hF⟩ := hF
  have := hl.additive x x
  have := hl.linear x x
  have := isEquivalence_mapFunctor hF x x
  let Φ := F.mapFunctor x x
  have hscal : ∀ {g : x ⟶ x}, (∀ η : g ⟶ g, ∃ c : k, η = c • 𝟙 g) → ¬Limits.IsZero g →
      ∃ b : (Φ.obj g).basis, ∀ d, d = b := fun {g} hg hg0 => by
    refine existsUnique_basis _ (fun η => ?_) fun hz => hg0 ?_
    · obtain ⟨η, rfl⟩ := Φ.map_surjective η
      obtain ⟨c, rfl⟩ := hg η
      exact ⟨c, by rw [Φ.map_smul, Φ.map_id]⟩
    · rw [Limits.IsZero.iff_id_eq_zero, ← Φ.map_id, ← Φ.map_zero] at hz
      exact (Limits.IsZero.iff_id_eq_zero _).2 (Φ.map_injective hz)
  obtain ⟨a, ha⟩ := hscal hx hx0
  have hι : ∀ p q : (F.obj x).ι, p = q := fun p q => by
    classical
    obtain ⟨a', ha'⟩ := existsUnique_basis (𝟙 (F.obj x)) (fun η => by
      let e := F.mapId x
      obtain ⟨η', hη'⟩ := Φ.map_surjective (e.hom ≫ η ≫ e.inv)
      obtain ⟨c, rfl⟩ := hx η'
      rw [Φ.map_smul, Φ.map_id] at hη'
      refine ⟨c, (cancel_epi e.hom).1 ((cancel_mono e.inv).1 ?_)⟩
      rw [Category.assoc]
      refine hη'.symm.trans ?_
      simp
      rfl)
      (fun hz => by
        have hz' : Limits.IsZero (Φ.obj (𝟙 x)) := hz.of_iso (F.mapId x)
        exact one_ne_zero (α := k) ((if_pos rfl).symm.trans
          (congrArg (fun m => Hom₂.mat m a a) ((Limits.IsZero.iff_id_eq_zero _).1 hz'))))
    exact (ha' p).trans (ha' q).symm
  exact ⟨⟨⟨(Φ.obj (𝟙 x)).src a⟩, fun _ => hι _ _⟩⟩

/-- In a 2-category equivalent to `2Vect` an object with scalar endomorphisms of its identity has
one simple 1-morphism to itself, the identity. -/
theorem nonempty_iso_id {k : Type u} [Field k] {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    (h : AreLinearlyBiequivalent k B (GradedTwoVect k PUnit.{1})) {x : B}
    (hx : ∀ η : 𝟙 x ⟶ 𝟙 x, ∃ c : k, η = c • 𝟙 (𝟙 x)) (hx0 : ¬Limits.IsZero (𝟙 x)) {f : x ⟶ x}
    (hf : ∀ η : f ⟶ f, ∃ c : k, η = c • 𝟙 f) (hf0 : ¬Limits.IsZero f) :
    Nonempty (f ≅ 𝟙 x) := by
  obtain ⟨F, hl, hF⟩ := h
  have := hl.additive x x
  have := hl.linear x x
  have := isEquivalence_mapFunctor hF x x
  let Φ := F.mapFunctor x x
  have hscal : ∀ {g : x ⟶ x}, (∀ η : g ⟶ g, ∃ c : k, η = c • 𝟙 g) → ¬Limits.IsZero g →
      ∃ b : (Φ.obj g).basis, ∀ d, d = b := fun {g} hg hg0 => by
    refine existsUnique_basis _ (fun η => ?_) fun hz => hg0 ?_
    · obtain ⟨η, rfl⟩ := Φ.map_surjective η
      obtain ⟨c, rfl⟩ := hg η
      exact ⟨c, by rw [Φ.map_smul, Φ.map_id]⟩
    · rw [Limits.IsZero.iff_id_eq_zero, ← Φ.map_id, ← Φ.map_zero] at hz
      exact (Limits.IsZero.iff_id_eq_zero _).2 (Φ.map_injective hz)
  obtain ⟨a, ha⟩ := hscal hx hx0
  obtain ⟨b, hb⟩ := hscal hf hf0
  obtain ⟨hι⟩ := nonempty_unique_summand ⟨hl, hF⟩ hx hx0
  exact ⟨Φ.preimageIso (relabel (f := Φ.obj f) (g := Φ.obj (𝟙 x))
    ⟨fun _ => a, fun _ => b, fun d => (hb d).symm, fun d => (ha d).symm⟩
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _))⟩

/-- In a nondegenerate 2-category an object of the centre with scalar endomorphisms has one simple
1-morphism to itself, the identity.  So the unit has no other invertible line in the centre. -/
theorem nonempty_iso_id_of_isNondegenerate {k : Type u} [Field k] [IsAlgClosed k] {B : Type*}
    [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {MB : MonoidalBicategory B} {Br : BraidedMonoidalBicategory MB.toTensorAssociator
      MB.pentagonator MB.associahedron MB.tensorUnit MB.twoUnitors}
    (h : IsNondegenerate k Br) {x : SyllepticCentre Br}
    (hx : ∀ η : 𝟙 x ⟶ 𝟙 x, ∃ c : k, η = c • 𝟙 (𝟙 x)) (hx0 : ¬Limits.IsZero (𝟙 x)) {f : x ⟶ x}
    (hf : ∀ η : f ⟶ f, ∃ c : k, η = c • 𝟙 f) (hf0 : ¬Limits.IsZero f) :
    Nonempty (f ≅ 𝟙 x) :=
  have ⟨_, F, _, hF, _⟩ := isNondegenerate_iff_exists_line.1 h
  nonempty_iso_id ⟨F, hF⟩ hx hx0 hf hf0

/-- Example: **centres are nondegenerate**, the Drinfeld centre of every fusion 2-category over the
complex numbers. -/
theorem isNondegenerate_drinfeldCentre {Z : Type*} [Bicategory Z]
    [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)] {MZ : MonoidalBicategory Z}
    {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
      MZ.tensorUnit MZ.twoUnitors}
    {C : Type 1} [Bicategory.{0, 1} C] [∀ a b : C, Preadditive (a ⟶ b)]
    [∀ a b : C, Linear ℂ (a ⟶ b)] {MC : MonoidalBicategory C} (hC : IsFusionTwoCategory ℂ MC)
    (h : IsLinearDrinfeldCentre Br ℂ MC) : IsNondegenerate ℂ Br :=
  CentreNondegenerate.isNondegenerate_of_isLinearDrinfeldCentre hC h

/-- Example: nondegeneracy is a condition on the centre alone.  Some braided fusion 2-category over
the complex numbers is nondegenerate and not equivalent to `2Vect`: the gauge theory whose point
particles are the unit and a fermion. -/
theorem exists_isNondegenerate_not_twoVect :
    ∃ (Z : Type 1) (_ : Bicategory.{0, 1} Z) (_ : ∀ a b : Z, Preadditive (a ⟶ b))
      (_ : ∀ a b : Z, Linear ℂ (a ⟶ b)) (MZ : MonoidalBicategory Z)
      (Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
        MZ.tensorUnit MZ.twoUnitors),
      IsFusionTwoCategory ℂ MZ ∧ IsNondegenerate ℂ Br ∧
        ¬ AreLinearlyBiequivalent ℂ Z (GradedTwoVect ℂ PUnit.{1}) := by
  obtain ⟨A, hA⟩ :=
    FurtherNotions.FusionTwo.exists_topologicalOrder_hasPointParticles FiniteSupergroup.fermionParity
  obtain ⟨Ψ, hΨ, -⟩ := FurtherProofs.EmergentFermions.exists_isFermion_of_hasPointParticles hA
    (by decide) (by simp)
  have := A.isFusionTwoCategory.isLinear.toLocallyLinear
  have hs := A.isFusionTwoCategory.isFiniteSemisimpleTwoCategory.isFiniteSemisimple
    A.monoidal.tensorUnit.unit A.monoidal.tensorUnit.unit
  have hscal (f : A.monoidal.tensorUnit.unit ⟶ A.monoidal.tensorUnit.unit) (hf : Simple f)
      (η : f ⟶ f) : ∃ c : ℂ, η = c • 𝟙 f :=
    SemisimpleAbelian.exists_smul_id_of_division ℂ
      (fun g => (eq_or_ne g 0).imp_right hs.isIso_of_ne_zero) (hs.2.1 _ _) η
  have := hΨ.simple_id
  have := hΨ.simple
  refine ⟨A.carrier, _, _, _, A.monoidal, A.braiding, A.isFusionTwoCategory, A.isNondegenerate,
    fun h => ?_⟩
  obtain ⟨i⟩ := nonempty_iso_id h (hscal _ hΨ.simple_id) (Simple.not_isZero _) (hscal _ hΨ.simple)
    (Simple.not_isZero _)
  exact hΨ.isEmpty_iso.false i

/-- An object sent to a line has scalar endomorphisms of a non-zero identity. -/
theorem scalar_id_of_unique {k : Type u} [Field k] {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {F : B ⥤ᵖ GradedTwoVect k PUnit.{1}} (hF : IsLinearBiequivalence k F) {x : B}
    (hx : Nonempty (Unique (F.obj x).ι)) :
    (∀ η : 𝟙 x ⟶ 𝟙 x, ∃ c : k, η = c • 𝟙 (𝟙 x)) ∧ ¬Limits.IsZero (𝟙 x) := by
  obtain ⟨hl, hF⟩ := hF
  obtain ⟨hu⟩ := hx
  have := hl.additive x x
  have := hl.linear x x
  have := isEquivalence_mapFunctor hF x x
  let Φ := F.mapFunctor x x
  let e : Φ.obj (𝟙 x) ≅ 𝟙 (F.obj x) := F.mapId x
  refine ⟨fun η => ⟨(e.inv ≫ Φ.map η ≫ e.hom).mat hu.default hu.default, Φ.map_injective ?_⟩,
    fun hz => ?_⟩
  · rw [Φ.map_smul, Φ.map_id]
    refine (cancel_epi e.inv).1 ((cancel_mono e.hom).1 ?_)
    rw [Category.assoc, Linear.comp_smul, Category.comp_id, Linear.smul_comp, e.inv_hom_id]
    refine hom₂_ext fun b c => ?_
    rw [hu.uniq b, hu.uniq c, smul_mat, id_mat, if_pos rfl, mul_one]
  · have hz' : Limits.IsZero (𝟙 (F.obj x)) := (Φ.map_isZero hz).of_iso e.symm
    have h1 := congrArg (fun m => Hom₂.mat m hu.default hu.default)
      ((Limits.IsZero.iff_id_eq_zero _).1 hz')
    rw [id_mat, if_pos rfl, zero_mat] at h1
    exact one_ne_zero h1

/-- The choice of an equivalence is harmless: in a nondegenerate 2-category every equivalence of the
centre with `2Vect` carries the unit, and every object over it, to a line. -/
theorem unique_of_isNondegenerate {k : Type u} [Field k] [IsAlgClosed k] {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {MB : MonoidalBicategory B}
    {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors}
    (h : IsNondegenerate k Br) {F : SyllepticCentre Br ⥤ᵖ GradedTwoVect k PUnit.{1}}
    (hF : IsLinearBiequivalence k F) {a : SyllepticCentre Br}
    (ha : a.obj = MB.tensorUnit.unit) : Nonempty (Unique (F.obj a).ι) := by
  obtain ⟨-, F', a', hF', ⟨ha', -⟩, hu⟩ := isNondegenerate_iff_exists_line.1 h
  obtain ⟨h₁, h₂⟩ := scalar_id_of_unique hF' hu
  let P : B → Prop := fun u => (∀ η : 𝟙 u ⟶ 𝟙 u, ∃ c : k, η = c • 𝟙 (𝟙 u)) ∧
    ¬Limits.IsZero (𝟙 u)
  have hP : P a'.obj := by
    refine ⟨fun η => ?_, fun hz => h₂ ?_⟩
    · obtain ⟨c, hc⟩ := h₁ (ObjectProperty.homMk η)
      exact ⟨c, congrArg (fun m => m.hom) hc⟩
    · exact (Limits.IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _
        ((Limits.IsZero.iff_id_eq_zero _).1 hz))
  have hP' : P a.obj := by rw [ha, ← ha']; exact hP
  refine nonempty_unique_summand hF (fun η => ?_) fun hz => hP'.2 ?_
  · obtain ⟨c, hc⟩ := hP'.1 η.hom
    exact ⟨c, ObjectProperty.hom_ext _ hc⟩
  · exact (Limits.IsZero.iff_id_eq_zero _).2
      (congrArg (fun m => m.hom) ((Limits.IsZero.iff_id_eq_zero _).1 hz))

/-- For a unit with scalar endomorphisms, as in a fusion 2-category, the line is no further
condition: any linear equivalence of the centre with `2Vect` will do. -/
theorem isNondegenerate_iff {k : Type u} [Field k] [IsAlgClosed k] {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {MB : MonoidalBicategory B}
    {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors}
    (hB : MB.IsLinear k)
    (hs : ∀ η : 𝟙 MB.tensorUnit.unit ⟶ 𝟙 MB.tensorUnit.unit, ∃ c : k, η = c • 𝟙 (𝟙 _))
    (h0 : ¬Limits.IsZero (𝟙 MB.tensorUnit.unit)) :
    IsNondegenerate k Br ↔
      AreLinearlyBiequivalent k (SyllepticCentre Br) (GradedTwoVect k PUnit.{1}) := by
  rw [isNondegenerate_iff_exists_line]
  obtain ⟨u, hu⟩ := Supplements.SyllepticCentre.exists_isUnitObject Br
  refine ⟨fun ⟨_, F, _, hF, _⟩ => ⟨F, hF⟩, fun ⟨F, hF⟩ => ⟨hB, F, u, hF, hu, ?_⟩⟩
  rw [← hu.1] at hs h0
  exact nonempty_unique_summand hF (x := u)
    (fun η => (hs η.hom).imp fun _ hc => ObjectProperty.hom_ext _ hc)
    fun hz => h0 ((Limits.IsZero.iff_id_eq_zero _).2
      (congrArg (fun m => m.hom) ((Limits.IsZero.iff_id_eq_zero _).1 hz)))

/-- The centre is generated by the unit: in a nondegenerate 2-category every object of the centre
with scalar endomorphisms of a non-zero identity is equivalent to the object over the unit. -/
theorem exists_equivalence_unit {k : Type u} [Field k] [IsAlgClosed k] {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {MB : MonoidalBicategory B}
    {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors}
    (h : IsNondegenerate k Br) {a x : SyllepticCentre Br} (ha : a.obj = MB.tensorUnit.unit)
    (hx : ∀ η : 𝟙 x ⟶ 𝟙 x, ∃ c : k, η = c • 𝟙 (𝟙 x)) (hx0 : ¬Limits.IsZero (𝟙 x)) :
    ∃ (f : a ⟶ x) (g : x ⟶ a), Nonempty (f ≫ g ≅ 𝟙 a) ∧ Nonempty (g ≫ f ≅ 𝟙 x) := by
  obtain ⟨-, F, -, hF', -⟩ := isNondegenerate_iff_exists_line.1 h
  obtain ⟨⟨⟨i⟩, hi⟩⟩ := unique_of_isNondegenerate h hF' ha
  obtain ⟨⟨⟨j⟩, hj⟩⟩ := nonempty_unique_summand hF' hx hx0
  have hF := hF'.isEquivalence
  have := fun p q => isEquivalence_mapFunctor hF p q
  let u : F.obj a ⟶ F.obj x := ⟨Unit, fun _ => i, fun _ => j, fun _ => Subsingleton.elim _ _⟩
  let v : F.obj x ⟶ F.obj a := ⟨Unit, fun _ => j, fun _ => i, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨f, ⟨e⟩⟩ := (⟨_, ⟨(F.mapFunctor a x).objObjPreimageIso u⟩⟩ :
    ∃ f, Nonempty ((F.mapFunctor a x).obj f ≅ u))
  obtain ⟨g, ⟨e'⟩⟩ := (⟨_, ⟨(F.mapFunctor x a).objObjPreimageIso v⟩⟩ :
    ∃ g, Nonempty ((F.mapFunctor x a).obj g ≅ v))
  refine ⟨f, g, ⟨(F.mapFunctor a a).preimageIso ?_⟩, ⟨(F.mapFunctor x x).preimageIso ?_⟩⟩
  · exact F.mapComp f g ≪≫ whiskerRightIso e _ ≪≫ whiskerLeftIso u e' ≪≫
      relabel (f := u ≫ v) (g := 𝟙 (F.obj a))
        ⟨fun _ => i, fun _ => Meet.mk () () rfl, fun p => Meet.ext rfl rfl,
          fun d => (hi d).symm⟩
        (fun _ => rfl) (fun _ => rfl) ≪≫ (F.mapId a).symm
  · exact F.mapComp g f ≪≫ whiskerRightIso e' _ ≪≫ whiskerLeftIso v e ≪≫
      relabel (f := v ≫ u) (g := 𝟙 (F.obj x))
        ⟨fun _ => j, fun _ => Meet.mk () () rfl, fun p => Meet.ext rfl rfl,
          fun d => (hj d).symm⟩
        (fun _ => rfl) (fun _ => rfl) ≪≫ (F.mapId x).symm

end HigherFusion.NondegenerateSanity
