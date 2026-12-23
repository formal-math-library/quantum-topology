import Canon.Lemmas.CategoryTheory.Triangulated.DualGluing
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Dualisability is local on a finite cover

Let finitely many monoidal localisations `l i ⊣ r i` of a monoidal triangulated category jointly
detect zero objects, each preserving what the others kill, the objects pushed forward from each
target being closed under tensoring with any object. Then an object has a dual as soon as all its
images have.

Every object is built from objects pushed forward along finitely many triangles, so universal
pairings into all objects are obtained from the local ones by the five lemma; that into the unit
restricts to the local dualities.

## Main results

* `CategoryTheory.Triangulated.prop_of_family`: objects are built from the pushed-forward ones.
* `CategoryTheory.Triangulated.exists_exactPairing_of_family`: dualisability is local.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped ZeroObject

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

section Family

variable {ι : Type*} {B : ι → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  [∀ i, HasShift (B i) ℤ] [∀ i, HasZeroObject (B i)]
  [∀ i, ∀ n : ℤ, (shiftFunctor (B i) n).Additive] [∀ i, Pretriangulated (B i)]
  {l : ∀ i, T ⥤ B i} [∀ i, (l i).CommShift ℤ] [∀ i, (l i).IsTriangulated]
  {r : ∀ i, B i ⥤ T} (adj : ∀ i, l i ⊣ r i) [∀ i, (r i).Full] [∀ i, (r i).Faithful]
  (hcover : ∀ M, (∀ i, IsZero ((l i).obj M)) → IsZero M)
  (hcomm : ∀ i j M, IsZero ((l j).obj M) → IsZero ((l j).obj ((r i).obj ((l i).obj M))))

include adj hcover hcomm in
/-- A triangulated property holds on a triangulated class of objects as soon as it holds of their
parts pushed forward from the members of the family. -/
theorem prop_of_family [Finite ι] (Q P : ObjectProperty T) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hQ : ∀ i M, Q M → Q ((r i).obj ((l i).obj M)))
    (hP : ∀ i M, Q M → P ((r i).obj ((l i).obj M))) {M : T} (hM : Q M) : P M := by
  suffices main : ∀ (t : List ι) (M : T), Q M → (∀ j, j ∉ t → IsZero ((l j).obj M)) → P M by
    have := Fintype.ofFinite ι
    exact main Finset.univ.toList M hM fun j hj => absurd (by simp) hj
  intro t
  induction t with
  | nil => exact fun M _ h => P.prop_of_isZero (hcover M fun i => h i List.not_mem_nil)
  | cons j t ih =>
    intro M hM h
    obtain ⟨F, a, δ, hT⟩ := distinguished_cocone_triangle₁ ((adj j).unit.app M)
    refine P.ext_of_isTriangulatedClosed₂ _ hT (ih F ?_ fun i hi => ?_) (hP j M hM)
    · exact Q.ext_of_isTriangulatedClosed₁ _ hT hM (hQ j M hM)
    · rcases eq_or_ne i j with rfl | hij
      · exact (Triangle.isZero₁_iff_isIso₂ _ ((l i).map_distinguished _ hT)).2
          (inferInstanceAs (IsIso ((l i).map ((adj i).unit.app M))))
      · have hi' : IsZero ((l i).obj M) := h i (by simp [hi, hij])
        exact Triangle.isZero₁_of_isZero₂₃ _ ((l i).map_distinguished _ hT) hi'
          (hcomm j i M hi')

include adj hcover hcomm in
/-- A triangulated property of all objects pushed forward holds of every object. -/
theorem prop_of_family_all [Finite ι] (P : ObjectProperty T) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (hP : ∀ i b, P ((r i).obj b)) (M : T) : P M := by
  have : (⊤ : ObjectProperty T).IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero _, trivial⟩
      isStableUnderShiftBy := fun _ => ⟨fun _ _ => trivial⟩
      toIsTriangulatedClosed₂ := .mk' fun _ _ _ _ => trivial }
  exact prop_of_family adj hcover hcomm ⊤ P (fun _ _ _ => trivial) (fun i M _ => hP i _)
    (M := M) trivial

end Family

variable [MonoidalCategory T] [MonoidalPreadditive T] [∀ X : T, (tensorRight X).CommShift ℤ]
  [∀ X : T, (tensorRight X).IsTriangulated]

/-- The objects into which there is a universal pairing with `x`. -/
def pairedWith (x : T) : ObjectProperty T :=
  fun W => ∃ (R : T) (e : R ⊗ x ⟶ W), IsTransposeUniversal e

/-- Between universal pairings into the ends of a triangle there is one into the middle. -/
theorem exists_pairing_middle {x : T} {S : Triangle T} (hS : S ∈ distTriang T) {R₁ R₃ : T}
    {e₁ : R₁ ⊗ x ⟶ S.obj₁} (he₁ : IsTransposeUniversal e₁)
    {e₃ : R₃ ⊗ x ⟶ S.obj₃} (he₃ : IsTransposeUniversal e₃) :
    ∃ (R : T) (e : R ⊗ x ⟶ S.obj₂) (p : R ⟶ R₃) (a : R₃ ⟶ R₁⟦(1 : ℤ)⟧) (q : R₁⟦(1 : ℤ)⟧ ⟶ R⟦(1 : ℤ)⟧),
      Triangle.mk p a q ∈ distTriang T ∧ p ▷ x ≫ e₃ = e ≫ S.mor₂ ∧ IsTransposeUniversal e := by
  have he₁' := (isTransposeUniversal_shiftPairing_iff e₁ 1).2 he₁
  obtain ⟨a, ha⟩ := (he₁' R₃).2 (e₃ ≫ S.mor₃)
  have ha' : a ▷ x ≫ shiftPairing e₁ 1 = e₃ ≫ S.mor₃ := ha
  obtain ⟨R, p, q, hR⟩ := distinguished_cocone_triangle₁ a
  have hW := rot_of_distTriang _ hS
  obtain ⟨e, he₁'', he₃''⟩ : ∃ e : R ⊗ x ⟶ S.obj₂, p ▷ x ≫ e₃ = e ≫ S.mor₂ ∧
      (q ▷ x ≫ ((tensorRight x).commShiftIso (1 : ℤ)).hom.app R) ≫ e⟦(1 : ℤ)⟧' =
        shiftPairing e₁ 1 ≫ (-S.mor₁⟦(1 : ℤ)⟧' ) := by
    obtain ⟨e, h₁, h₂⟩ := complete_distinguished_triangle_morphism₁ _ _
      ((tensorRight x).map_distinguished _ hR) hW e₃ (shiftPairing e₁ 1) ha'
    exact ⟨e, h₁, h₂⟩
  refine ⟨R, e, p, a, q, hR, he₁'', (isTransposeUniversal_shiftPairing_iff e (1 : ℤ)).1 ?_⟩
  refine bijective_of_five (M := x) (a₀ := a) (a₁ := q) (a₂ := p⟦(1 : ℤ)⟧' )
    (a₃ := a⟦(1 : ℤ)⟧' ) (b₀ := S.mor₃) (b₁ := -S.mor₁⟦(1 : ℤ)⟧' ) (b₂ := S.mor₂⟦(1 : ℤ)⟧' )
    (b₃ := S.mor₃⟦(1 : ℤ)⟧' ) (e₀ := e₃) (e₁ := shiftPairing e₁ 1) (e₃ := shiftPairing e₃ 1)
    (e₄ := shiftPairing (shiftPairing e₁ 1) 1) ha' ?_ ?_ ?_ (comp_distTriang_mor_zero₂₃ _ hR)
    ?_ ?_ ?_ ?_ ?_ he₃ he₁' ((isTransposeUniversal_shiftPairing_iff e₃ 1).2 he₃)
    ((isTransposeUniversal_shiftPairing_iff _ 1).2 he₁')
  · rw [shiftPairing, ← assoc]; exact he₃''
  · rw [shift_transpose, he₁'', shiftPairing, Functor.map_comp, assoc]
  · rw [shift_transpose, ha', shiftPairing, Functor.map_comp, assoc]
  · rw [← Functor.map_comp]
    exact (congrArg _ (comp_distTriang_mor_zero₂₃ _ hS)).trans (Functor.map_zero _ _ _)
  · intro Z f hf
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hR f hf
    exact ⟨g, hg.symm⟩
  · intro Z f hf
    obtain ⟨g, hg⟩ : ∃ g, f = g ≫ (-p⟦(1 : ℤ)⟧' ) :=
      Triangle.coyoneda_exact₃ _ (rot_of_distTriang _ (rot_of_distTriang _ hR)) f (by
        change f ≫ (-a⟦(1 : ℤ)⟧' ) = 0
        rw [Preadditive.comp_neg, hf, neg_zero])
    exact ⟨-g, by rw [hg, Preadditive.neg_comp, Preadditive.comp_neg]⟩
  · intro Z f hf
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hW f hf
    exact ⟨g, hg.symm⟩
  · intro Z f hf
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hW f hf
    exact ⟨g, hg.symm⟩

instance (x : T) : (pairedWith x).IsClosedUnderIsomorphisms :=
  ⟨fun j ⟨R, e, he⟩ => ⟨R, e ≫ j.hom, he.of_iso (𝟙 R) j.hom (by simp)⟩⟩

instance (x : T) : (pairedWith x).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, 0, 0, fun Z =>
    ⟨fun _ _ _ => (isZero_zero T).eq_of_tgt _ _, fun _ => ⟨0, (isZero_zero T).eq_of_tgt _ _⟩⟩⟩
  isStableUnderShiftBy n := ⟨fun W ⟨R, e, he⟩ =>
    ⟨R⟦n⟧, shiftPairing e n, (isTransposeUniversal_shiftPairing_iff e n).2 he⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun S hS ⟨_, _, he₁⟩ ⟨_, _, he₃⟩ => by
    obtain ⟨R, e, -, -, -, -, -, he⟩ := exists_pairing_middle hS he₁ he₃
    exact ⟨R, e, he⟩

variable {ι : Type*} {B : ι → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  [∀ i, HasShift (B i) ℤ] [∀ i, HasZeroObject (B i)]
  [∀ i, ∀ n : ℤ, (shiftFunctor (B i) n).Additive] [∀ i, Pretriangulated (B i)]
  [∀ i, MonoidalCategory (B i)] [∀ i, MonoidalPreadditive (B i)]
  {l : ∀ i, T ⥤ B i} [∀ i, (l i).Monoidal] [∀ i, (l i).CommShift ℤ] [∀ i, (l i).IsTriangulated]

/-- Universal pairings into objects killed by `L` start at objects killed by `L`. -/
def pairingsKilled (x : T) (i : ι) : ObjectProperty T :=
  fun W => ∀ (R : T) (e : R ⊗ x ⟶ W), IsTransposeUniversal e → IsZero ((l i).obj R)

variable {r : ∀ i, B i ⥤ T} (adj : ∀ i, l i ⊣ r i) [∀ i, (r i).Full] [∀ i, (r i).Faithful]
  [∀ i, (r i).CommShift ℤ]
  (hcover : ∀ M, (∀ i, IsZero ((l i).obj M)) → IsZero M)
  (hcomm : ∀ i j M, IsZero ((l j).obj M) → IsZero ((l j).obj ((r i).obj ((l i).obj M))))
  (hid : ∀ i W X, IsIso ((adj i).unit.app W) → IsIso ((adj i).unit.app (W ⊗ X)))

include adj hcover hcomm hid in
/-- **Dualisability is local on a finite cover.** -/
theorem exists_exactPairing_of_family [Finite ι] (x : T)
    (hx : ∀ i, ∃ d : B i, Nonempty (ExactPairing ((l i).obj x) d)) :
    ∃ D : T, Nonempty (ExactPairing x D) := by
  choose d P using hx
  let _ := fun i => (P i).some
  have hloc : ∀ i W, IsIso ((adj i).unit.app W) →
      ∃ e : (W ⊗ (r i).obj (d i)) ⊗ x ⟶ W,
        IsTransposeUniversal (mapPairing (l i) e) ∧ IsTransposeUniversal e :=
    fun i W hW => exists_local_pairing (adj i) (d i) hW (hid i W _ hW)
  -- universal pairings exist into every object
  have hall : ∀ W, pairedWith x W := fun W =>
    prop_of_family_all adj hcover hcomm (pairedWith x) (fun i b => by
      obtain ⟨e, -, he⟩ := hloc i ((r i).obj b) inferInstance
      exact ⟨_, e, he⟩) W
  -- those into objects killed on one open start at objects killed there
  have hkill : ∀ i F, IsZero ((l i).obj F) → pairingsKilled (l := l) x i F := fun i F hF => by
    let Q : ObjectProperty T := fun M => IsZero ((l i).obj M)
    have : Q.IsClosedUnderIsomorphisms := ⟨fun j h => h.of_iso ((l i).mapIso j).symm⟩
    have : Q.IsTriangulated :=
      { exists_zero := ⟨0, isZero_zero _, (l i).map_isZero (isZero_zero _)⟩
        isStableUnderShiftBy := fun n => ⟨fun M (hM : IsZero ((l i).obj M)) =>
          ((shiftFunctor (B i) n).map_isZero hM).of_iso (((l i).commShiftIso n).app M)⟩
        toIsTriangulatedClosed₂ := .mk' fun _ hT h₁ h₃ =>
          Triangle.isZero₂_of_isZero₁₃ _ ((l i).map_distinguished _ hT) h₁ h₃ }
    let K : ObjectProperty T := pairingsKilled (l := l) x i
    have : K.IsClosedUnderIsomorphisms :=
      ⟨fun {W W'} j h R e he => h R (e ≫ j.inv) (he.of_iso (𝟙 R) j.inv (by simp))⟩
    have of_one : ∀ {W R : T} (e : R ⊗ x ⟶ W), IsTransposeUniversal e → Q R → K W :=
      fun e he hR R' e' he' => by
        obtain ⟨θ, hθ, -⟩ := he'.exists_isIso he
        exact hR.of_iso ((l i).mapIso (asIso θ))
    have : K.IsTriangulated :=
      { exists_zero := ⟨0, isZero_zero _, of_one (R := 0) (0 : 0 ⊗ x ⟶ 0) (fun Z =>
          ⟨fun _ _ _ => (isZero_zero T).eq_of_tgt _ _,
            fun _ => ⟨0, (isZero_zero T).eq_of_tgt _ _⟩⟩)
          ((l i).map_isZero (isZero_zero _))⟩
        isStableUnderShiftBy := fun n => ⟨fun W hW => by
          obtain ⟨R, e, he⟩ := hall W
          exact of_one _ ((isTransposeUniversal_shiftPairing_iff e n).2 he)
            (Q.le_shift n _ (hW R e he))⟩
        toIsTriangulatedClosed₂ := .mk' fun S hS h₁ h₃ => by
          obtain ⟨R₁, e₁, he₁⟩ := hall S.obj₁
          obtain ⟨R₃, e₃, he₃⟩ := hall S.obj₃
          obtain ⟨R, e, p, a, q, hR, -, he⟩ := exists_pairing_middle hS he₁ he₃
          exact of_one e he (Q.ext_of_isTriangulatedClosed₁ _ hR (h₃ R₃ e₃ he₃)
            (Q.le_shift (1 : ℤ) _ (h₁ R₁ e₁ he₁))) }
    exact prop_of_family adj hcover hcomm Q K (fun j M hM => hcomm j i M hM) (fun j M hM => by
      obtain ⟨e, -, he⟩ := hloc j ((r j).obj ((l j).obj M)) inferInstance
      exact of_one e he (((tensorRight ((l i).obj ((r j).obj (d j)))).map_isZero
        (hcomm j i M hM)).of_iso (Functor.Monoidal.μIso (l i) _ _).symm)) (M := F) hF
  -- the pairing into the unit restricts to the local dualities
  obtain ⟨D, e, he⟩ := hall (𝟙_ T)
  have hdual : ∀ i W, IsTransposeUniversal (pairingAt (mapUnitPairing (l i) e) W) := fun i W => by
    let η' : 𝟙_ T ⟶ (r i).obj ((l i).obj (𝟙_ T)) := (adj i).unit.app (𝟙_ T)
    obtain ⟨F, a, δ, hT⟩ := distinguished_cocone_triangle₁ η'
    have hη : IsIso ((l i).map η') := inferInstanceAs (IsIso ((l i).map ((adj i).unit.app _)))
    have hF : IsZero ((l i).obj F) :=
      (Triangle.isZero₁_iff_isIso₂ _ ((l i).map_distinguished _ hT)).2 hη
    obtain ⟨R₁, e₁, he₁⟩ := hall F
    obtain ⟨e₃, he₃', he₃⟩ := hloc i ((r i).obj ((l i).obj (𝟙_ T))) inferInstance
    obtain ⟨R, e', p, hp, hp', he'⟩ : ∃ (R : T) (e' : R ⊗ x ⟶ 𝟙_ T) (p : R ⟶ _),
        p ▷ x ≫ e₃ = e' ≫ η' ∧ IsIso ((l i).map p) ∧ IsTransposeUniversal e' := by
      obtain ⟨R, e', p, b, q, hR, hp, he'⟩ := exists_pairing_middle hT he₁ he₃
      have hz : IsZero ((l i).obj (R₁⟦(1 : ℤ)⟧)) :=
        ((shiftFunctor (B i) (1 : ℤ)).map_isZero (hkill i F hF R₁ e₁ he₁)).of_iso
          (((l i).commShiftIso (1 : ℤ)).app R₁)
      exact ⟨R, e', p, hp,
        (Triangle.isZero₃_iff_isIso₁ _ ((l i).map_distinguished _ hR)).1 hz, he'⟩
    have h : IsTransposeUniversal (mapUnitPairing (l i) e') := by
      refine he₃'.of_iso ((l i).map p) (inv ((l i).map η') ≫ η (l i)) ?_
      have hpe : (l i).map p ▷ (l i).obj x ≫ mapPairing (l i) e₃ =
          mapPairing (l i) e' ≫ (l i).map η' := by
        rw [mapPairing, μ_natural_left_assoc, ← Functor.map_comp, hp, Functor.map_comp,
          mapPairing, assoc]
      rw [reassoc_of% hpe, IsIso.hom_inv_id_assoc, mapUnitPairing, mapPairing, assoc]
    have h' : IsTransposeUniversal (ε_ ((l i).obj x) (d i)) := by
      refine (isTransposeUniversal_pairingAt ((l i).obj x) (d i) (𝟙_ (B i))).of_iso
        (λ_ (d i)).inv (𝟙 _) ?_
      rw [pairingAt_unit, assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
        id_comp, comp_id]
    obtain ⟨θ, hθ, hθe⟩ := h.exists_isIso h'
    obtain ⟨φ, hφ, hφe⟩ := he.exists_isIso he'
    exact ((isTransposeUniversal_pairingAt ((l i).obj x) (d i) W).pairingAt_of_iso θ hθe)
      |>.pairingAt_of_iso ((l i).map φ) (by
        rw [mapUnitPairing, mapUnitPairing, μ_natural_left_assoc, ← Functor.map_comp_assoc, hφe])
  -- so the pairing is universal everywhere
  suffices hev : ∀ W, IsTransposeUniversal (pairingAt e W) by
    obtain ⟨E, -⟩ := exists_exactPairing_of_pairingAt e hev
    exact ⟨D, ⟨E⟩⟩
  let V : ObjectProperty T := fun W => ∀ n : ℤ, IsTransposeUniversal (pairingAt e (W⟦n⟧))
  have hiso : ∀ {W W' : T}, (W ≅ W') → IsTransposeUniversal (pairingAt e W) →
      IsTransposeUniversal (pairingAt e W') := fun {W W'} j h =>
    h.of_iso (j.inv ▷ D) j.hom (by
      rw [← assoc, pairingAt_naturality, assoc, j.inv_hom_id, comp_id])
  have hfive : ∀ S ∈ distTriang T, V S.obj₁ → V S.obj₃ →
      IsTransposeUniversal (pairingAt e S.obj₂) := fun S hS h₁ h₃ => by
    have hi := inv_rot_of_distTriang _ hS
    refine bijective_of_five (M := x) (a₀ := S.invRotate.mor₁ ▷ D) (a₁ := S.mor₁ ▷ D)
      (a₂ := S.mor₂ ▷ D) (a₃ := S.mor₃ ▷ D) (b₀ := S.invRotate.mor₁) (b₁ := S.mor₁)
      (b₂ := S.mor₂) (b₃ := S.mor₃)
      (pairingAt_naturality e _) (pairingAt_naturality e _)
      (pairingAt_naturality e _) (pairingAt_naturality e _) ?_
      (comp_distTriang_mor_zero₂₃ _ hS) ?_ ?_ ?_ ?_
      (h₃ (-1)) (hiso ((shiftFunctorZero T ℤ).app _) (h₁ 0))
      (hiso ((shiftFunctorZero T ℤ).app _) (h₃ 0)) (h₁ 1)
    · have h : S.invRotate.mor₁ ≫ S.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hi
      exact (comp_whiskerRight _ _ _).symm.trans
        ((congrArg (· ▷ D) h).trans MonoidalPreadditive.zero_whiskerRight)
    · intro Z f hf
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ ((tensorRight D).map_distinguished _ hS) f hf
      exact ⟨g, hg.symm⟩
    · intro Z f hf
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ ((tensorRight D).map_distinguished _ hS) f (by
        exact (assoc f (S.mor₃ ▷ D) _).symm.trans ((congrArg (· ≫ _) hf).trans zero_comp))
      exact ⟨g, hg.symm⟩
    · intro Z f hf
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hi f hf
      exact ⟨g, hg.symm⟩
    · intro Z f hf
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hS f hf
      exact ⟨g, hg.symm⟩
  have : V.IsClosedUnderIsomorphisms := ⟨fun j h n => hiso ((shiftFunctor T n).mapIso j) (h n)⟩
  have hshift : ∀ (W : T) (m : ℤ), V W → V (W⟦m⟧) := fun W m h n =>
    hiso ((shiftFunctorAdd T m n).app W) (h (m + n))
  have : V.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero _, fun n Z =>
        have h0 : IsZero ((0 : T)⟦n⟧) := (shiftFunctor T n).map_isZero (isZero_zero _)
        have h0' : IsZero ((0 : T)⟦n⟧ ⊗ D) := (tensorRight D).map_isZero h0
        ⟨fun _ _ _ => h0'.eq_of_tgt _ _, fun _ => ⟨h0'.from_ Z, h0.eq_of_tgt _ _⟩⟩⟩
      isStableUnderShiftBy := fun m => ⟨fun W h => hshift W m h⟩
      toIsTriangulatedClosed₂ := .mk' fun S hS h₁ h₃ n =>
        hfive _ (Triangle.shift_distinguished _ hS n) (hshift _ n h₁) (hshift _ n h₃) }
  refine fun W => hiso ((shiftFunctorZero T ℤ).app W)
    (prop_of_family_all adj hcover hcomm V (fun i b n => ?_) W 0)
  refine hiso (((r i).commShiftIso n).app b) ?_
  have hb : IsIso ((adj i).unit.app ((r i).obj (b⟦n⟧))) := inferInstance
  exact isTransposeUniversal_pairingAt_of_unit_isIso (adj i) hb (hid i _ _ hb) (hdual i _)

end CategoryTheory.Triangulated
