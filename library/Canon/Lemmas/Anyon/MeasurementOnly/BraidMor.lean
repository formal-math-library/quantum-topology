import Canon.Anyon.MeasurementOnly.Points
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.TensorCat.Measurement.Layout
import Canon.Lemmas.TensorCat.Unitary

/-!
# The action of braids on the charges at points of a line

`Anyon.braidMor g x y h` is functorial in the braid, its value at a generator is the exchange of
two neighbouring factors, and in a unitary braided category it is unitary.

## Main results

* `Anyon.lineAction_mk`: the action on any morphism is composition with `braidMor`.
* `Anyon.braidMor_one`, `Anyon.braidMor_mul`, `Anyon.braidMor_inv_comp`: functoriality.
* `Anyon.braidMor_σ`: the value at a generator.
* `Anyon.dagger_braidMor`: unitarity.
* `Anyon.Acts g l m f`: the braid `g` acts on the product of the list `l` by `f`; it acts so on
  lists of charges `x` exactly when `f` is `braidMor g x y` (`Anyon.Acts.braidMor`).
* `Anyon.Acts.frame`: the action of every braid is a frame of crossings, and
  `Anyon.exists_acts_of_frame`: every frame is the action of some braid.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Anyon

open Braid (BraidGroup)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism put in front of a morphism into the products of lists. -/
def LineHom.precomp {u v : C} {N : ℕ} (f : u ⟶ v) (e : LineHom v N) : LineHom u N :=
  ⟨e.1, f ≫ e.2⟩

/-- Two morphisms into the product of one list are equal when their bundles with the list
are. -/
theorem LineHom.hom_eq {u : C} {N : ℕ} {l : {l : List C // l.length = N}}
    {f f' : u ⟶ chargeTensor l.1} (h : (⟨l, f⟩ : LineHom u N) = ⟨l, f'⟩) : f = f' :=
  eq_of_heq (Sigma.mk.inj_iff.1 h).2

variable [BraidedCategory C]

/-- The action of braids commutes with putting a morphism in front. -/
theorem lineAction_precomp {u v : C} {N : ℕ} (f : u ⟶ v) (g : BraidGroup N) (e : LineHom v N) :
    lineAction u N g (e.precomp f) = (lineAction v N g e).precomp f := by
  induction g using Braid.BraidGroup.induction_σ generalizing e with
  | one => simp
  | gen i =>
    unfold lineAction
    rw [Braid.BraidGroup.lift_σ, Braid.BraidGroup.lift_σ]
    exact Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _))
  | mul x y hx hy => simp only [map_mul, Equiv.Perm.mul_apply, hy, hx]
  | inv x hx =>
    apply (lineAction u N x).injective
    rw [hx]
    simp [map_inv]

/-- The action of a braid on a morphism into the product of the charges `x` is composition with
`braidMor`. -/
theorem lineAction_mk {u : C} {N : ℕ} (g : BraidGroup N) (x y : Fin N → C)
    (h : ∀ i, y (Braid.BraidGroup.toPerm N g i) = x i) (f : u ⟶ chargeObj x) :
    lineAction u N g ⟨⟨List.ofFn x, List.length_ofFn⟩, f⟩ =
      ⟨⟨List.ofFn y, List.length_ofFn⟩, f ≫ braidMor g x y h⟩ := by
  have h1 := lineAction_precomp f g
    (⟨⟨List.ofFn x, List.length_ofFn⟩, 𝟙 (chargeObj x)⟩ : LineHom (chargeObj x) N)
  simp only [LineHom.precomp, Category.comp_id] at h1
  rw [h1]
  refine LineHom.ext' (lineAction_ofFn_fst g x y h) ?_
  simp [braidMor]

/-- Equal braids act equally. -/
theorem braidMor_congr {N : ℕ} {g g' : BraidGroup N} (hg : g = g') (x y : Fin N → C)
    (h : ∀ i, y (Braid.BraidGroup.toPerm N g i) = x i) :
    braidMor g x y h = braidMor g' x y (hg ▸ h) := by
  subst hg; rfl

/-- The trivial braid acts as the identity. -/
@[simp]
theorem braidMor_one {N : ℕ} (x : Fin N → C)
    (h : ∀ i, x (Braid.BraidGroup.toPerm N 1 i) = x i) : braidMor 1 x x h = 𝟙 _ := by
  have h1 := lineAction_mk 1 x x h (𝟙 _)
  rw [map_one, Category.id_comp] at h1
  exact (LineHom.hom_eq h1).symm

/-- A product of braids acts by its right factor first. -/
theorem braidMor_mul {N : ℕ} (g g' : BraidGroup N) (x y z : Fin N → C)
    (h' : ∀ i, y (Braid.BraidGroup.toPerm N g' i) = x i)
    (h : ∀ i, z (Braid.BraidGroup.toPerm N g i) = y i)
    (hp : ∀ i, z (Braid.BraidGroup.toPerm N (g * g') i) = x i) :
    braidMor (g * g') x z hp = braidMor g' x y h' ≫ braidMor g y z h := by
  have h1 := lineAction_mk (g * g') x z hp (𝟙 _)
  have h2 := lineAction_mk g' x y h' (𝟙 _)
  have h3 := lineAction_mk g y z h (𝟙 _ ≫ braidMor g' x y h')
  rw [map_mul] at h1
  have h4 := LineHom.hom_eq (h1.symm.trans ((congrArg (lineAction (chargeObj x) N g) h2).trans h3))
  simpa using h4

/-- The inverse braid acts by the inverse morphism. -/
@[reassoc]
theorem braidMor_inv_comp {N : ℕ} (g : BraidGroup N) (x y : Fin N → C)
    (h : ∀ i, y (Braid.BraidGroup.toPerm N g i) = x i)
    (h' : ∀ i, x (Braid.BraidGroup.toPerm N g⁻¹ i) = y i) :
    braidMor g⁻¹ y x h' ≫ braidMor g x y h = 𝟙 _ := by
  rw [← braidMor_mul g g⁻¹ y x y h' h (by simp), braidMor_congr (mul_inv_cancel g),
    braidMor_one]

/-- The inverse braid acts by the inverse morphism, in the other order. -/
@[reassoc]
theorem braidMor_comp_inv {N : ℕ} (g : BraidGroup N) (x y : Fin N → C)
    (h : ∀ i, y (Braid.BraidGroup.toPerm N g i) = x i)
    (h' : ∀ i, x (Braid.BraidGroup.toPerm N g⁻¹ i) = y i) :
    braidMor g x y h ≫ braidMor g⁻¹ y x h' = 𝟙 _ := by
  rw [← braidMor_mul g⁻¹ g x y x h h' (by simp), braidMor_congr (inv_mul_cancel g),
    braidMor_one]

/-- A generator acts by the exchange of two neighbouring factors. -/
theorem braidMor_σ {N : ℕ} (i : Fin (N - 1)) (x y : Fin N → C)
    (h : ∀ k, y (Braid.BraidGroup.toPerm N (Braid.BraidGroup.σ i) k) = x k) :
    ∃ e : swapAt i.val (List.ofFn x) = List.ofFn y,
      braidMor (Braid.BraidGroup.σ i) x y h =
        (crossAt i.val (List.ofFn x)).hom ≫ eqToHom (congrArg chargeTensor e) := by
  have h1 := lineAction_ofFn_fst (Braid.BraidGroup.σ i) x y h
  have h2 : lineAction (chargeObj x) N (Braid.BraidGroup.σ i)
      ⟨⟨List.ofFn x, List.length_ofFn⟩, 𝟙 _⟩ =
        ⟨⟨swapAt i.val (List.ofFn x), (length_swapAt _ _).trans List.length_ofFn⟩,
          𝟙 _ ≫ (crossAt i.val (List.ofFn x)).hom⟩ := by
    unfold lineAction
    rw [Braid.BraidGroup.lift_σ]
    rfl
  rw [h2] at h1
  refine ⟨h1, ?_⟩
  have h3 := lineAction_mk (Braid.BraidGroup.σ i) x y h (𝟙 _)
  rw [h2, Category.id_comp, Category.id_comp] at h3
  have h4 : (⟨⟨swapAt i.val (List.ofFn x), (length_swapAt _ _).trans List.length_ofFn⟩,
      (crossAt i.val (List.ofFn x)).hom⟩ : LineHom (chargeObj x) N) =
      ⟨⟨List.ofFn y, List.length_ofFn⟩,
        (crossAt i.val (List.ofFn x)).hom ≫ eqToHom (congrArg chargeTensor h1)⟩ :=
    LineHom.ext' h1 rfl
  exact (LineHom.hom_eq (h4.symm.trans h3)).symm

/-! ### The action on lists of charges -/

/-- The braid `g` acts on the product of the list `l` by the morphism `f` onto that of `m`. -/
def Acts {N : ℕ} (g : BraidGroup N) (l m : {l : List C // l.length = N})
    (f : chargeTensor l.1 ⟶ chargeTensor m.1) : Prop :=
  ∀ (u : C) (φ : u ⟶ chargeTensor l.1), lineAction u N g ⟨l, φ⟩ = ⟨m, φ ≫ f⟩

/-- On every list a braid acts by some morphism. -/
theorem exists_acts {N : ℕ} (g : BraidGroup N) (l : {l : List C // l.length = N}) :
    ∃ (m : {l : List C // l.length = N}) (f : chargeTensor l.1 ⟶ chargeTensor m.1),
      Acts g l m f := by
  refine ⟨(lineAction (chargeTensor l.1) N g ⟨l, 𝟙 _⟩).1,
    (lineAction (chargeTensor l.1) N g ⟨l, 𝟙 _⟩).2, fun u φ => ?_⟩
  have h := lineAction_precomp φ g (⟨l, 𝟙 _⟩ : LineHom (chargeTensor l.1) N)
  simp only [LineHom.precomp, Category.comp_id] at h
  exact h

/-- The trivial braid acts by the identity. -/
theorem Acts.one {N : ℕ} (l : {l : List C // l.length = N}) :
    Acts (1 : BraidGroup N) l l (𝟙 _) := fun u φ => by
  rw [map_one, Category.comp_id]; rfl

/-- Actions compose. -/
theorem Acts.mul {N : ℕ} {g g' : BraidGroup N} {l m n : {l : List C // l.length = N}}
    {f : chargeTensor l.1 ⟶ chargeTensor m.1} {f' : chargeTensor m.1 ⟶ chargeTensor n.1}
    (h : Acts g l m f) (h' : Acts g' m n f') : Acts (g' * g) l n (f ≫ f') := fun u φ => by
  rw [map_mul]
  exact ((congrArg (lineAction u N g') (h u φ)).trans (h' u _)).trans
    (by rw [Category.assoc])

/-- The inverse braid acts by the inverse morphism. -/
theorem Acts.inv {N : ℕ} {g : BraidGroup N} {l m : {l : List C // l.length = N}}
    {e : chargeTensor l.1 ≅ chargeTensor m.1} (h : Acts g l m e.hom) :
    Acts g⁻¹ m l e.inv := fun u φ => by
  rw [map_inv]
  exact Equiv.Perm.inv_eq_iff_eq.2
    ((h u (φ ≫ e.inv)).trans (by rw [Category.assoc, e.inv_hom_id, Category.comp_id])).symm

/-- A generator acts by the exchange of two neighbouring factors. -/
theorem acts_σ {N : ℕ} (i : Fin (N - 1)) (l : {l : List C // l.length = N}) :
    Acts (Braid.BraidGroup.σ i) l ⟨swapAt i.val l.1, (length_swapAt _ _).trans l.2⟩
      (crossAt i.val l.1).hom := fun u φ => by
  unfold lineAction
  rw [Braid.BraidGroup.lift_σ]
  rfl

/-- The target of an action may be replaced by an equal list. -/
theorem Acts.congr {N : ℕ} {g : BraidGroup N} {l m m' : {l : List C // l.length = N}}
    {f : chargeTensor l.1 ⟶ chargeTensor m.1} (h : Acts g l m f) (e : m.1 = m'.1) :
    Acts g l m' (f ≫ eqToHom (congrArg chargeTensor e)) := by
  obtain rfl := Subtype.ext e
  simpa using h

/-- The action on the charges `x` is `braidMor`. -/
theorem Acts.braidMor {N : ℕ} {g : BraidGroup N} {x y : Fin N → C}
    {f : chargeObj x ⟶ chargeObj y}
    (h : Acts g ⟨List.ofFn x, List.length_ofFn⟩ ⟨List.ofFn y, List.length_ofFn⟩ f) :
    ∃ hp, braidMor g x y hp = f := by
  have hp : ∀ i, y (Braid.BraidGroup.toPerm N g i) = x i := fun i => by
    have h1 := getElem?_lineAction (chargeObj x) g
      ⟨⟨List.ofFn x, List.length_ofFn⟩, 𝟙 (chargeObj x)⟩ i
    rw [show lineAction (chargeObj x) N g ⟨⟨List.ofFn x, List.length_ofFn⟩, 𝟙 (chargeObj x)⟩ = _
      from h (chargeObj x) (𝟙 _)] at h1
    simpa using h1
  refine ⟨hp, ?_⟩
  have h1 := (lineAction_mk g x y hp (𝟙 _)).symm.trans (h (chargeObj x) (𝟙 _))
  simpa using LineHom.hom_eq h1

/-- A morphism into the product of a list, with a further strand `a` in front. -/
def LineHom.cons (a : C) {u : C} {N : ℕ} (e : LineHom u N) : LineHom (a ⊗ u) (N + 1) :=
  ⟨⟨a :: e.1.1, congrArg Nat.succ e.1.2⟩, a ◁ e.2⟩

/-- The action commutes with a further strand in front. -/
theorem lineAction_cons (a : C) {u : C} {N : ℕ} (g : BraidGroup N) (e : LineHom u N) :
    lineAction (a ⊗ u) (N + 1) (Braid.BraidGroup.shiftHom 1 (show 1 + N ≤ N + 1 by omega) g) (e.cons a) =
      (lineAction u N g e).cons a := by
  induction g using Braid.BraidGroup.induction_σ generalizing e with
  | one => simp
  | gen i =>
    rw [Braid.BraidGroup.shiftHom_σ]
    unfold lineAction
    rw [Braid.BraidGroup.lift_σ, Braid.BraidGroup.lift_σ]
    change crossPerm (a ⊗ u) (N + 1) (1 + i.val) (e.cons a) =
      (crossPerm u N i.val e).cons a
    rw [Nat.add_comm 1 i.val]
    exact Sigma.ext rfl (heq_of_eq (MonoidalCategory.whiskerLeft_comp a e.2 _).symm)
  | mul x y hx hy => simp only [map_mul, Equiv.Perm.mul_apply, hy, hx]
  | inv x hx =>
    apply (lineAction (a ⊗ u) (N + 1) (Braid.BraidGroup.shiftHom 1 (show 1 + N ≤ N + 1 by omega) x)).injective
    rw [hx]
    simp [map_inv]

/-- A braid moved one place to the right acts behind a further strand. -/
theorem Acts.cons {N : ℕ} {g : BraidGroup N} {l m : {l : List C // l.length = N}}
    {f : chargeTensor l.1 ⟶ chargeTensor m.1} (h : Acts g l m f) (a : C) :
    Acts (Braid.BraidGroup.shiftHom 1 (show 1 + N ≤ N + 1 by omega) g)
      (⟨a :: l.1, congrArg Nat.succ l.2⟩ : {l : List C // l.length = N + 1})
      ⟨a :: m.1, congrArg Nat.succ m.2⟩ (a ◁ f) := fun u φ => by
  have h1 := lineAction_cons a g (⟨l, 𝟙 _⟩ : LineHom (chargeTensor l.1) N)
  rw [show lineAction (chargeTensor l.1) N g ⟨l, 𝟙 _⟩ = _ from h _ (𝟙 _)] at h1
  have h2 := lineAction_precomp φ (Braid.BraidGroup.shiftHom 1 (show 1 + N ≤ N + 1 by omega) g)
    (LineHom.cons a (⟨l, 𝟙 _⟩ : LineHom (chargeTensor l.1) N))
  have h3 := h2.trans (congrArg (LineHom.precomp φ) h1)
  simp only [LineHom.precomp, LineHom.cons, MonoidalCategory.whiskerLeft_id,
    Category.id_comp] at h3
  have e : φ ≫ 𝟙 (a ⊗ chargeTensor l.1) = φ := Category.comp_id φ
  refine Eq.trans ?_ h3
  exact congrArg (fun ψ => lineAction u (N + 1) _
    (⟨⟨a :: l.1, congrArg Nat.succ l.2⟩, ψ⟩ : LineHom u (N + 1))) e.symm

/-! ### Frames -/

omit [BraidedCategory C] in
/-- The product of a list of charges is the product of its strands. -/
theorem chargeTensor_eq_strands : ∀ l : List C, chargeTensor l = Measurement.strands l
  | [] => rfl
  | a :: l => congrArg (a ⊗ ·) (chargeTensor_eq_strands l)

omit [BraidedCategory C] in
/-- An action at the front is natural in equalities of tails. -/
theorem atFirst_eqToHom {a b a' b' R R' : C} (p : a ⊗ b ⟶ a' ⊗ b') (e : R = R') :
    eqToHom (congrArg (fun r => a ⊗ b ⊗ r) e) ≫ Measurement.atFirst p R' ≫
        eqToHom (congrArg (fun r => a' ⊗ b' ⊗ r) e.symm) =
      Measurement.atFirst p R := by
  subst e; simp

/-- The exchange of two neighbouring factors, and its inverse, are frames of crossings. -/
theorem frame_crossAt : ∀ (i : ℕ) (l : List C),
    Measurement.Frame l (swapAt i l)
      (eqToHom (chargeTensor_eq_strands l).symm ≫ (crossAt i l).hom ≫
        eqToHom (chargeTensor_eq_strands _)) ∧
    Measurement.Frame (swapAt i l) l
      (eqToHom (chargeTensor_eq_strands _).symm ≫ (crossAt i l).inv ≫
        eqToHom (chargeTensor_eq_strands l))
  | 0, a :: b :: l => by
    refine ⟨?_, ?_⟩
    · refine (congrArg (Measurement.Frame (a :: b :: l) (b :: a :: l)) ?_).mpr
        (Measurement.Frame.cross a b l)
      exact atFirst_eqToHom _ (chargeTensor_eq_strands l).symm
    · refine (congrArg (Measurement.Frame (b :: a :: l) (a :: b :: l)) ?_).mpr
        (Measurement.Frame.crossInv b a l)
      change _ ≫ (((α_ b a (chargeTensor l)).inv ≫ (β_ a b).inv ▷ chargeTensor l) ≫
        (α_ a b (chargeTensor l)).hom) ≫ _ = _
      rw [Category.assoc (α_ b a (chargeTensor l)).inv]
      exact atFirst_eqToHom (β_ a b).inv (chargeTensor_eq_strands l).symm
  | 0, [] => by
    constructor <;>
    · refine (congrArg (Measurement.Frame ([] : List C) []) ?_).mpr (Measurement.Frame.id [])
      simp [crossAt, swapAt, chargeTensor]
      rfl
  | 0, [x] => by
    constructor <;>
    · refine (congrArg (Measurement.Frame [x] [x]) ?_).mpr (Measurement.Frame.id [x])
      simp [crossAt, swapAt, chargeTensor]
      rfl
  | i + 1, a :: l => by
    obtain ⟨h₁, h₂⟩ := frame_crossAt i l
    constructor
    · refine (congrArg (Measurement.Frame (a :: l) (a :: swapAt i l)) ?_).mpr (h₁.cons a)
      simp [crossAt, whiskerLeft_eqToHom, chargeTensor, swapAt]
    · refine (congrArg (Measurement.Frame (a :: swapAt i l) (a :: l)) ?_).mpr (h₂.cons a)
      simp [crossAt, whiskerLeft_eqToHom, chargeTensor, swapAt]
  | _ + 1, [] => by
    constructor <;>
    · refine (congrArg (Measurement.Frame ([] : List C) []) ?_).mpr (Measurement.Frame.id [])
      simp [crossAt, swapAt, chargeTensor]
      rfl

/-- Every action of a braid is a frame of crossings. -/
theorem Acts.frame {N : ℕ} {g : BraidGroup N} {l m : {l : List C // l.length = N}}
    {f : chargeTensor l.1 ⟶ chargeTensor m.1} (h : Acts g l m f) :
    Measurement.Frame l.1 m.1
      (eqToHom (chargeTensor_eq_strands _).symm ≫ f ≫ eqToHom (chargeTensor_eq_strands _)) := by
  suffices key : (∀ l : {l : List C // l.length = N}, ∃ m f, Acts g l m f ∧
      Measurement.Frame l.1 m.1
        (eqToHom (chargeTensor_eq_strands _).symm ≫ f ≫ eqToHom (chargeTensor_eq_strands _))) ∧
      ∀ l : {l : List C // l.length = N}, ∃ m f, Acts g⁻¹ l m f ∧
      Measurement.Frame l.1 m.1
        (eqToHom (chargeTensor_eq_strands _).symm ≫ f ≫ eqToHom (chargeTensor_eq_strands _)) by
    obtain ⟨m', f', h', hf'⟩ := key.1 l
    have h1 : (⟨m', 𝟙 _ ≫ f'⟩ : LineHom (chargeTensor l.1) N) = ⟨m, 𝟙 _ ≫ f⟩ :=
      (h' _ (𝟙 _)).symm.trans (h _ (𝟙 _))
    obtain rfl : m' = m := congrArg Sigma.fst h1
    obtain rfl : f' = f := by simpa using LineHom.hom_eq h1
    exact hf'
  clear h f m l
  induction g using Braid.BraidGroup.induction_σ with
  | one =>
    constructor <;>
    · intro l
      refine ⟨l, 𝟙 _, by simpa using Acts.one l, ?_⟩
      simpa using Measurement.Frame.id l.1
  | gen i =>
    refine ⟨fun l => ⟨_, _, acts_σ i l, (frame_crossAt i.val l.1).1⟩, fun l => ?_⟩
    have h1 : Acts (Braid.BraidGroup.σ i) ⟨swapAt i.val l.1, (length_swapAt _ _).trans l.2⟩ l
        ((crossAt i.val (swapAt i.val l.1)) ≪≫
          eqToIso (congrArg chargeTensor (swapAt_swapAt i.val l.1))).hom :=
      (acts_σ i ⟨swapAt i.val l.1, (length_swapAt _ _).trans l.2⟩).congr
        (swapAt_swapAt i.val l.1)
    refine ⟨_, _, h1.inv, ?_⟩
    have h2 := (frame_crossAt i.val (swapAt i.val l.1)).2
    revert h2
    generalize crossAt i.val (swapAt i.val l.1) = e
    revert e
    generalize swapAt_swapAt i.val l.1 = q
    revert q
    generalize swapAt i.val (swapAt i.val l.1) = l'
    intro q
    subst q
    intro e h2
    simpa using h2
  | mul x y hx hy =>
    constructor
    · intro l
      obtain ⟨m, f, h₁, hf₁⟩ := hy.1 l
      obtain ⟨n, f', h₂, hf₂⟩ := hx.1 m
      exact ⟨n, _, h₁.mul h₂, by simpa using hf₁.comp hf₂⟩
    · intro l
      obtain ⟨m, f, h₁, hf₁⟩ := hx.2 l
      obtain ⟨n, f', h₂, hf₂⟩ := hy.2 m
      exact ⟨n, _, by simpa [mul_inv_rev] using h₁.mul h₂, by simpa using hf₁.comp hf₂⟩
  | inv x hx => exact ⟨hx.2, by simpa using hx.1⟩

/-- Every frame of crossings is the action of a braid, on lists. -/
theorem exists_acts_of_frame {l m : List C}
    {f : Measurement.strands l ⟶ Measurement.strands m} (hf : Measurement.Frame l m f)
    {N : ℕ} (hl : l.length = N) :
    ∃ (g : BraidGroup N) (hm : m.length = N),
      Acts g ⟨l, hl⟩ ⟨m, hm⟩
        (eqToHom (chargeTensor_eq_strands l) ≫ f ≫ eqToHom (chargeTensor_eq_strands m).symm) := by
  induction hf generalizing N with
  | id l => exact ⟨1, hl, by simpa using Acts.one ⟨l, hl⟩⟩
  | cross a b l =>
    refine ⟨Braid.BraidGroup.σ ⟨0, by simp at hl; omega⟩, by simpa using hl, ?_⟩
    intro u φ
    refine (acts_σ ⟨0, by simp at hl; omega⟩ ⟨a :: b :: l, hl⟩ u φ).trans ?_
    exact congrArg (fun f => (⟨⟨b :: a :: l, by simpa using hl⟩, φ ≫ f⟩ : LineHom u N))
      (atFirst_eqToHom _ (chargeTensor_eq_strands l)).symm
  | crossInv a b l =>
    refine ⟨(Braid.BraidGroup.σ ⟨0, by simp at hl; omega⟩)⁻¹, by simpa using hl, ?_⟩
    intro u φ
    refine ((acts_σ ⟨0, by simp at hl; omega⟩
      ⟨b :: a :: l, by simpa using hl⟩).inv u φ).trans ?_
    refine congrArg (fun f => (⟨⟨b :: a :: l, by simpa using hl⟩, φ ≫ f⟩ : LineHom u N)) ?_
    refine Eq.trans ?_ (atFirst_eqToHom _ (chargeTensor_eq_strands l)).symm
    change ((α_ a b (chargeTensor l)).inv ≫ (β_ b a).inv ▷ chargeTensor l) ≫
      (α_ b a (chargeTensor l)).hom = _
    simp [Measurement.atFirst]
  | @cons a l m f _ ih =>
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hl; omega⟩
    obtain ⟨g, hm, hg⟩ := ih (N := N) (by simpa using hl)
    refine ⟨Braid.BraidGroup.shiftHom 1 (by omega) g, by simpa using hm, ?_⟩
    intro u φ
    refine (hg.cons a u φ).trans ?_
    refine congrArg (fun f => (⟨⟨a :: m, by simpa using hm⟩, φ ≫ f⟩ : LineHom u (N + 1))) ?_
    simp [whiskerLeft_eqToHom, chargeTensor]
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨g, hm, hg⟩ := ih₁ hl
    obtain ⟨g', hn, hg'⟩ := ih₂ hm
    exact ⟨g' * g, hn, by simpa using hg.mul hg'⟩

section Unitary

open TensorCat DaggerCategory

variable [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryBraidedFusion C]

/-- The exchange of two neighbouring factors is unitary. -/
theorem dagger_crossAt : ∀ (i : ℕ) (l : List C),
    dagger (crossAt i l).hom = (crossAt i l).inv
  | 0, a :: b :: l => by
    change dagger ((α_ a b (chargeTensor l)).inv ≫ (β_ a b).hom ▷ chargeTensor l ≫
        (α_ b a (chargeTensor l)).hom) =
      ((α_ b a (chargeTensor l)).inv ≫ (β_ a b).inv ▷ chargeTensor l) ≫
        (α_ a b (chargeTensor l)).hom
    rw [dagger_comp, dagger_comp, IsUnitaryFusion.dagger_associator,
      IsUnitaryFusion.dagger_associator_inv, IsUnitaryFusion.dagger_whiskerRight,
      IsUnitaryBraidedFusion.dagger_braiding]
  | 0, [] => dagger_id _
  | 0, [_] => dagger_id _
  | i + 1, a :: l => by
    change dagger (a ◁ (crossAt i l).hom) = a ◁ (crossAt i l).inv
    rw [IsUnitaryFusion.dagger_whiskerLeft, dagger_crossAt i l]
  | _ + 1, [] => dagger_id _

/-- The action of a braid is unitary. -/
theorem dagger_braidMor {N : ℕ} (g : BraidGroup N) (x y : Fin N → C)
    (h : ∀ i, y (Braid.BraidGroup.toPerm N g i) = x i)
    (h' : ∀ i, x (Braid.BraidGroup.toPerm N g⁻¹ i) = y i) :
    dagger (braidMor g x y h) = braidMor g⁻¹ y x h' := by
  induction g using Braid.BraidGroup.induction_σ generalizing x y with
  | one =>
    obtain rfl : y = x := funext fun i => by simpa using h i
    rw [braidMor_one, dagger_id, braidMor_congr inv_one, braidMor_one]
  | gen i =>
    obtain ⟨e, he⟩ := braidMor_σ i x y h
    have hinv : eqToHom (congrArg chargeTensor e).symm ≫ (crossAt i.val (List.ofFn x)).inv =
        braidMor (Braid.BraidGroup.σ i)⁻¹ y x h' := by
      refine eq_comm.1 ?_
      have := braidMor_inv_comp (Braid.BraidGroup.σ i) x y h h'
      rw [he] at this
      rw [← Category.comp_id (braidMor _ y x h')]
      simpa using congrArg (· ≫ eqToHom (congrArg chargeTensor e).symm ≫
        (crossAt i.val (List.ofFn x)).inv) this
    rw [← hinv, he, dagger_comp, dagger_crossAt, DaggerCategory.dagger_eqToHom]
  | mul a b ha hb =>
    let z : Fin N → C := fun i => x ((Braid.BraidGroup.toPerm N b)⁻¹ i)
    have hz : ∀ i, z (Braid.BraidGroup.toPerm N b i) = x i := fun i => by simp [z]
    have hy : ∀ i, y (Braid.BraidGroup.toPerm N a i) = z i := fun i => by
      have := h ((Braid.BraidGroup.toPerm N b)⁻¹ i)
      simpa [z] using this
    have hz' : ∀ i, x (Braid.BraidGroup.toPerm N b⁻¹ i) = z i := fun i => by simp [z, map_inv]
    have hy' : ∀ i, z (Braid.BraidGroup.toPerm N a⁻¹ i) = y i := fun i => by
      rw [← hy, map_inv]; simp
    rw [braidMor_mul a b x z y hz hy, dagger_comp, ha z y hy hy', hb x z hz hz',
      braidMor_congr (mul_inv_rev a b),
      braidMor_mul b⁻¹ a⁻¹ y z x hy' hz']
  | inv a ha =>
    have hx : ∀ i, x (Braid.BraidGroup.toPerm N a i) = y i := by simpa using h'
    rw [← ha y x hx h, dagger_dagger, braidMor_congr (inv_inv a)]

end Unitary

end Anyon
