import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaBlocks
import Mathlib.CategoryTheory.Grothendieck
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Lifts in a family of categories over Segal's category

Let `P` be a functor from `SegalGamma × K` to categories whose Segal functors are equivalences.
In the category of elements of `P` an arrow whose component in the fibre is invertible is
cocartesian, and the arrows into an object over `(⟨k⟩, n)` are the tuples of arrows into its `k`
entries. So every family of `k` objects over `(⟨1⟩, n)` has a lift and a total, and arrows of
lifts over maps that preserve the fold induce arrows of totals, functorially.

## Main definitions and results

* `HigherCat.GammaFibred.IsCocart`, `HigherCat.GammaFibred.factor`
* `HigherCat.GammaFibred.existsUnique_hom`: arrows into an object with entries.
* `HigherCat.GammaFibred.Fam`, with `lift`, `proj`, `total`, `toTotal`, and
  `HigherCat.GammaFibred.onTotal`.
-/

universe u

open CategoryTheory

namespace HigherCat.GammaFibred

section Base

variable {B : Type} [Category.{0} B] {P : B ⥤ Cat.{u, u}}

/-- An arrow with invertible component in the fibre. -/
def IsCocart {X Y : Grothendieck P} (f : X ⟶ Y) : Prop :=
  IsIso f.fiber

section Cocart

variable {X Y Z : Grothendieck P}

/-- Two arrows with one base after a cocartesian one are equal when the composites are. -/
theorem hom_ext_of_isCocart {f : X ⟶ Y} (hf : IsCocart f) {h h' : Y ⟶ Z}
    (hb : h.base = h'.base) (e : f ≫ h = f ≫ h') : h = h' := by
  obtain ⟨b, φ⟩ := h
  obtain ⟨b', φ'⟩ := h'
  obtain rfl : b = b' := hb
  have : IsIso f.fiber := hf
  have := Grothendieck.congr e
  simp only [Grothendieck.comp_fiber, eqToHom_trans_assoc, cancel_epi] at this
  rw [this]

/-- An arrow whose base factors through a cocartesian one factors through it. -/
theorem exists_factor {f : X ⟶ Y} (hf : IsCocart f) (g : X ⟶ Z) (b : Y.base ⟶ Z.base)
    (hb : g.base = f.base ≫ b) : ∃ h : Y ⟶ Z, h.base = b ∧ f ≫ h = g := by
  have : IsIso f.fiber := hf
  refine ⟨⟨b, (P.map b).toFunctor.map (inv f.fiber) ≫ eqToHom (by rw [hb]; simp) ≫ g.fiber⟩, rfl,
    Grothendieck.ext _ _ hb.symm ?_⟩
  simp only [Grothendieck.comp_fiber, ← Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id]
  simp
  erw [eqToHom_trans_assoc]
  simp

/-- The factorisation through a cocartesian arrow. -/
noncomputable def factor {f : X ⟶ Y} (hf : IsCocart f) (g : X ⟶ Z) (b : Y.base ⟶ Z.base)
    (hb : g.base = f.base ≫ b) : Y ⟶ Z :=
  (exists_factor hf g b hb).choose

/-- The base of a factorisation. -/
theorem factor_base {f : X ⟶ Y} (hf : IsCocart f) (g : X ⟶ Z) (b : Y.base ⟶ Z.base)
    (hb : g.base = f.base ≫ b) : (factor hf g b hb).base = b :=
  (exists_factor hf g b hb).choose_spec.1

/-- A factorisation after the cocartesian arrow. -/
@[reassoc]
theorem comp_factor {f : X ⟶ Y} (hf : IsCocart f) (g : X ⟶ Z) (b : Y.base ⟶ Z.base)
    (hb : g.base = f.base ≫ b) : f ≫ factor hf g b hb = g :=
  (exists_factor hf g b hb).choose_spec.2

/-- Composites of cocartesian arrows are cocartesian. -/
theorem IsCocart.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCocart f) (hg : IsCocart g) :
    IsCocart (f ≫ g) := by
  have : IsIso f.fiber := hf
  have : IsIso g.fiber := hg
  change IsIso (f ≫ g).fiber
  rw [Grothendieck.comp_fiber]
  infer_instance

/-- An arrow after a cocartesian one is cocartesian when the composite is. -/
theorem IsCocart.of_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCocart f) (hfg : IsCocart (f ≫ g)) :
    IsCocart g := by
  have : IsIso f.fiber := hf
  have h : IsIso (f ≫ g).fiber := hfg
  rw [Grothendieck.comp_fiber, isIso_comp_left_iff, isIso_comp_left_iff] at h
  exact h

/-- Identities are cocartesian. -/
theorem isCocart_id (X : Grothendieck P) : IsCocart (𝟙 X) := by
  change IsIso (𝟙 X : X ⟶ X).fiber
  rw [Grothendieck.id_fiber]
  infer_instance

/-- Identifications are cocartesian. -/
theorem isCocart_eqToHom (h : X = Y) : IsCocart (eqToHom h) := by
  subst h
  exact isCocart_id X

/-- The push of an object of a fibre along a map of the base. -/
def push {c d : B} (t : c ⟶ d) (z : P.obj c) :
    (⟨c, z⟩ : Grothendieck P) ⟶ ⟨d, (P.map t).toFunctor.obj z⟩ :=
  ⟨t, 𝟙 _⟩

/-- The base of a push. -/
theorem push_base {c d : B} (t : c ⟶ d) (z : P.obj c) : (push t z).base = t :=
  rfl

/-- The component of a push. -/
theorem push_fiber {c d : B} (t : c ⟶ d) (z : P.obj c) : (push t z).fiber = 𝟙 _ :=
  rfl

/-- The push along a map of the base is cocartesian. -/
theorem isCocart_push {c d : B} (t : c ⟶ d) (z : P.obj c) : IsCocart (push t z) :=
  show IsIso (𝟙 ((P.map t).toFunctor.obj z)) from inferInstance

end Cocart

section Vertical

variable {c : B}

/-- The vertical arrow of an arrow of a fibre. -/
def vert {z z' : P.obj c} (v : z ⟶ z') : (⟨c, z⟩ : Grothendieck P) ⟶ (⟨c, z'⟩ : Grothendieck P) :=
  ⟨𝟙 c, eqToHom (show (P.map (𝟙 c)).toFunctor.obj z = z by simp) ≫ v⟩

/-- The base of a vertical arrow. -/
theorem vert_base {z z' : P.obj c} (v : z ⟶ z') : (vert v).base = 𝟙 _ :=
  rfl

/-- Vertical identities. -/
theorem vert_id (z : P.obj c) : vert (𝟙 z) = 𝟙 ((⟨c, z⟩ : Grothendieck P)) :=
  Grothendieck.ext _ _ rfl (by simp [vert]; erw [eqToHom_trans])

/-- Vertical composites. -/
theorem vert_comp {z z' z'' : P.obj c} (v : z ⟶ z') (w : z' ⟶ z'') :
    vert (v ≫ w) = vert v ≫ vert w := by
  refine Grothendieck.ext _ _ (Category.comp_id (𝟙 _)).symm ?_
  have := Functor.congr_hom (congrArg Cat.Hom.toFunctor (P.map_id c)) v
  simp [vert, this, eqToHom_map]
  repeat erw [eqToHom_trans_assoc]

/-- A vertical arrow determines the arrow of the fibre. -/
theorem vert_injective {z z' : P.obj c} :
    Function.Injective (vert : (z ⟶ z') → ((⟨c, z⟩ : Grothendieck P) ⟶ (⟨c, z'⟩ : Grothendieck P))) := fun v w h => by
  have := Grothendieck.congr h
  simp [vert] at this
  erw [eqToHom_trans_assoc] at this
  exact (cancel_epi _).1 this

/-- An arrow over an identity is vertical. -/
theorem exists_vert_eq {z z' : P.obj c} (h : (⟨c, z⟩ : Grothendieck P) ⟶ (⟨c, z'⟩ : Grothendieck P))
    (hb : h.base = 𝟙 _) : ∃ v : z ⟶ z', vert v = h :=
  ⟨eqToHom (by rw [hb]; simp) ≫ h.fiber, Grothendieck.ext _ _ hb.symm (by simp [vert]; erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])⟩

/-- A vertical arrow is cocartesian exactly when it is invertible. -/
theorem isCocart_vert_iff {z z' : P.obj c} (v : z ⟶ z') :
    IsCocart (vert v) ↔ IsIso v := by
  have h : (P.map (𝟙 c)).toFunctor.obj z = z := by simp
  change IsIso (eqToHom h ≫ v) ↔ _
  exact isIso_comp_left_iff _ v

/-- Vertical arrows of invertible arrows are invertible. -/
theorem isIso_vert {z z' : P.obj c} (v : z ⟶ z') [IsIso v] :
    IsIso (vert v) :=
  ⟨vert (inv v), by rw [← vert_comp, IsIso.hom_inv_id, vert_id],
    by rw [← vert_comp, IsIso.inv_hom_id, vert_id]⟩

end Vertical

end Base

variable {K : Type} [Category.{0} K] (P : SegalGamma × K ⥤ Cat.{u, u})

/-- The object over `(⟨k⟩, n)` given by an object of the fibre. -/
abbrev pt (k : ℕ) (n : K) (z : P.obj ((k : SegalGamma), n)) : Grothendieck P :=
  ⟨((k : SegalGamma), n), z⟩

/-- A map of finite pointed sets beside a map of `K`. -/
abbrev hom₂ {k l : ℕ} {n m : K} (r : @Quiver.Hom SegalGamma _ k l) (θ : n ⟶ m) :
    @Quiver.Hom (SegalGamma × K) _ ((k : SegalGamma), n) ((l : SegalGamma), m) :=
  (r, θ)

variable {P}

/-- The Segal functors of `P` are equivalences. -/
def HasSegalEquivalences (P : SegalGamma × K ⥤ Cat.{u, u}) : Prop :=
  ∀ (k : ℕ) (n : K), (Functor.pi' fun a : Fin k =>
    (P.map (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))).toFunctor).IsEquivalence

variable (hP : HasSegalEquivalences P)

section Entries

variable {k : ℕ} {n : K} {z : P.obj ((k : SegalGamma), n)}
  {w : Fin k → P.obj (((1 : ℕ) : SegalGamma), n)}
  {p : ∀ a, pt P k n z ⟶ pt P 1 n (w a)}
  (hb : ∀ a, (p a).base = hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))
  (hp : ∀ a, IsCocart (p a))

include hP hb hp in
/-- The arrows into an object with entries are the tuples of arrows into the entries. -/
theorem existsUnique_hom {X : Grothendieck P} (b : X.base ⟶ ((k : SegalGamma), n))
    (g : ∀ a, X ⟶ pt P 1 n (w a))
    (hg : ∀ a, (g a).base = b ≫ hom₂ (SegalGamma.segalMorphism k a) (𝟙 n)) :
    ∃! h : X ⟶ pt P k n z, h.base = b ∧ ∀ a, h ≫ p a = g a := by
  have := hP k n
  -- reduce to the standard entries
  let T : ∀ a, pt P k n z ⟶
      pt P 1 n ((P.map (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))).toFunctor.obj z) :=
    fun a => push (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n)) z
  let β : ∀ a, pt P 1 n ((P.map (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))).toFunctor.obj z) ⟶
      pt P 1 n (w a) := fun a => factor (f := T a) (isCocart_push _ _) (p a) (𝟙 _) (by
    rw [hb a]; exact (Category.comp_id _).symm)
  have hβ : ∀ a, IsCocart (β a) := fun a =>
    IsCocart.of_comp (f := T a) (isCocart_push _ _) (by rw [comp_factor]; exact hp a)
  choose v hv using fun a => exists_vert_eq (β a) (factor_base _ _ _ _)
  have : ∀ a, IsIso (v a) := fun a => (isCocart_vert_iff _).1 (by rw [hv]; exact hβ a)
  have hT : ∀ a, T a ≫ vert (v a) = p a := fun a => by rw [hv, comp_factor]
  let S := Functor.pi' fun a : Fin k =>
    (P.map (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))).toFunctor
  -- the components of the arrows
  have e : ∀ a, (P.map (b ≫ hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))).toFunctor.obj X.fiber =
      (P.map (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))).toFunctor.obj
        ((P.map b).toFunctor.obj X.fiber) := fun a =>
    congrArg (fun F : P.obj X.base ⟶ P.obj (((1 : ℕ) : SegalGamma), n) =>
      F.toFunctor.obj X.fiber) (P.map_comp _ _)
  have hT' : ∀ (φ : (P.map b).toFunctor.obj X.fiber ⟶ z) (a : Fin k),
      (⟨b, φ⟩ : X ⟶ pt P k n z) ≫ T a =
        ⟨b ≫ hom₂ (SegalGamma.segalMorphism k a) (𝟙 n), eqToHom (e a) ≫ S.map φ a⟩ := fun φ a =>
    Grothendieck.ext _ _ rfl (by
      simp only [T, Grothendieck.comp_fiber, push_fiber]
      erw [Category.comp_id, Category.id_comp]
      rfl)
  have hg' : ∀ a, ∃ ψ : S.obj ((P.map b).toFunctor.obj X.fiber) a ⟶ S.obj z a,
      (⟨b ≫ hom₂ (SegalGamma.segalMorphism k a) (𝟙 n), eqToHom (e a) ≫ ψ⟩ :
        X ⟶ pt P 1 n (S.obj z a)) = g a ≫ vert (inv (v a)) := fun a => by
    have hb' : (g a ≫ vert (inv (v a))).base = b ≫ hom₂ (SegalGamma.segalMorphism k a) (𝟙 n) := by
      rw [Grothendieck.comp_base, vert_base, Category.comp_id]
      exact hg a
    generalize g a ≫ vert (inv (v a)) = q at hb' ⊢
    obtain ⟨b', φ'⟩ := q
    obtain rfl : b' = b ≫ hom₂ (SegalGamma.segalMorphism k a) (𝟙 n) := hb'
    exact ⟨eqToHom (e a).symm ≫ φ', congrArg (Grothendieck.Hom.mk _)
      ((eqToHom_trans_assoc (e a) (e a).symm _).trans (Category.id_comp _))⟩
  choose ψ hψ using hg'
  have comp : ∀ (φ : (P.map b).toFunctor.obj X.fiber ⟶ z) (a : Fin k),
      (⟨b, φ⟩ : X ⟶ pt P k n z) ≫ p a = g a ↔ S.map φ a = ψ a := by
    intro φ a
    rw [← hT a, ← Category.assoc]
    constructor
    · intro h
      have h' : (⟨b, φ⟩ : X ⟶ pt P k n z) ≫ T a = g a ≫ vert (inv (v a)) := by
        rw [← h, Category.assoc, ← vert_comp, IsIso.hom_inv_id, vert_id, Category.comp_id]
      rw [hT', ← hψ] at h'
      have := Grothendieck.congr h'
      simp only [eqToHom_refl] at this
      erw [Category.id_comp] at this
      exact (cancel_epi (eqToIso (e a)).hom).1 this
    · intro h
      rw [hT', h]
      erw [hψ]
      rw [Category.assoc, ← vert_comp, IsIso.inv_hom_id, vert_id, Category.comp_id]
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨φ, hφ⟩ := S.map_surjective ψ
    exact ⟨⟨b, φ⟩, rfl, fun a => (comp φ a).2 (congrFun hφ a)⟩
  · rintro ⟨b₁, φ₁⟩ ⟨b₂, φ₂⟩ ⟨hb₁, h₁⟩ ⟨hb₂, h₂⟩
    obtain rfl : b₁ = b := hb₁
    obtain rfl : b₂ = b₁ := hb₂
    obtain rfl : φ₁ = φ₂ := S.map_injective
      (funext fun a => ((comp φ₁ a).1 (h₁ a)).trans ((comp φ₂ a).1 (h₂ a)).symm)
    rfl

include hP hb hp in
/-- An arrow into an object with entries is cocartesian when its composites with the entries
are. -/
theorem isCocart_of_entries {X : Grothendieck P} {h : X ⟶ pt P k n z}
    (hh : ∀ a, IsCocart (h ≫ p a)) : IsCocart h := by
  have := hP k n
  let S := Functor.pi' fun a : Fin k =>
    (P.map (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))).toFunctor
  suffices IsIso (S.map h.fiber) from isIso_of_reflects_iso h.fiber S
  rw [isIso_pi_iff]
  intro a
  have : IsIso (p a).fiber := hp a
  have h' : IsIso ((P.map (p a).base).toFunctor.map h.fiber ≫ (p a).fiber) := by
    have := hh a
    unfold IsCocart at this
    rw [Grothendieck.comp_fiber, isIso_comp_left_iff] at this
    exact this
  rw [isIso_comp_right_iff, hb a] at h'
  exact h'

end Entries

/-- A family of objects over `(⟨1⟩, n)`. -/
structure Fam (P : SegalGamma × K ⥤ Cat.{u, u}) (n : K) : Type u where
  /-- The number of entries. -/
  len : ℕ
  /-- The entries. -/
  obj : Fin len → P.obj (((1 : ℕ) : SegalGamma), n)

namespace Fam

variable {n m : K}

/-- Families with equal entries are equal. -/
theorem ext' {X Y : Fam P n} (h : X.len = Y.len) (e : ∀ a, X.obj a = Y.obj (Fin.cast h a)) :
    X = Y := by
  obtain ⟨k, x⟩ := X
  obtain ⟨l, y⟩ := Y
  obtain rfl : k = l := h
  obtain rfl : x = y := funext e
  rfl

include hP in
/-- Every family has a lift. -/
theorem exists_lift (X : Fam P n) : ∃ (z : P.obj ((X.len : SegalGamma), n))
    (p : ∀ a, pt P X.len n z ⟶ pt P 1 n (X.obj a)),
    ∀ a, (p a).base = hom₂ (SegalGamma.segalMorphism X.len a) (𝟙 n) ∧ IsCocart (p a) := by
  have := hP X.len n
  let S := Functor.pi' fun a : Fin X.len =>
    (P.map (hom₂ (SegalGamma.segalMorphism X.len a) (𝟙 n))).toFunctor
  let i := S.objObjPreimageIso X.obj
  exact ⟨S.objPreimage X.obj, fun a => ⟨hom₂ (SegalGamma.segalMorphism X.len a) (𝟙 n), i.hom a⟩,
    fun a => ⟨rfl, show IsIso ((Pi.isoApp i a).hom) from inferInstance⟩⟩

/-- The lift of a family. -/
noncomputable def lift (X : Fam P n) : Grothendieck P :=
  pt P X.len n (X.exists_lift hP).choose

/-- The entries of the lift. -/
noncomputable def proj (X : Fam P n) (a : Fin X.len) : X.lift hP ⟶ pt P 1 n (X.obj a) :=
  (X.exists_lift hP).choose_spec.choose a

/-- The base of an entry. -/
theorem proj_base (X : Fam P n) (a : Fin X.len) :
    (X.proj hP a).base = hom₂ (SegalGamma.segalMorphism X.len a) (𝟙 n) :=
  ((X.exists_lift hP).choose_spec.choose_spec a).1

/-- The entries are cocartesian. -/
theorem isCocart_proj (X : Fam P n) (a : Fin X.len) : IsCocart (X.proj hP a) :=
  ((X.exists_lift hP).choose_spec.choose_spec a).2

section LiftMap

variable {Z : Grothendieck P} {X : Fam P n} (b : Z.base ⟶ ((X.len : SegalGamma), n))
  (g : ∀ a, Z ⟶ pt P 1 n (X.obj a))
  (hg : ∀ a, (g a).base = b ≫ hom₂ (SegalGamma.segalMorphism X.len a) (𝟙 n))

/-- The arrow into a lift with given composites with the entries. -/
noncomputable def toLift : Z ⟶ X.lift hP :=
  (existsUnique_hom hP (X.proj_base hP) (X.isCocart_proj hP) b g hg).exists.choose

/-- The base of an arrow into a lift. -/
theorem toLift_base : (toLift hP b g hg).base = b :=
  (existsUnique_hom hP (X.proj_base hP) (X.isCocart_proj hP) b g hg).exists.choose_spec.1

/-- The composites of an arrow into a lift with the entries. -/
@[reassoc]
theorem toLift_proj (a : Fin X.len) : toLift hP b g hg ≫ X.proj hP a = g a :=
  (existsUnique_hom hP (X.proj_base hP) (X.isCocart_proj hP) b g hg).exists.choose_spec.2 a

end LiftMap

/-- Arrows into a lift with one base and equal composites with the entries are equal. -/
theorem hom_ext {Z : Grothendieck P} {X : Fam P n} {h h' : Z ⟶ X.lift hP}
    (hb : h.base = h'.base) (e : ∀ a, h ≫ X.proj hP a = h' ≫ X.proj hP a) : h = h' :=
  (existsUnique_hom hP (X.proj_base hP) (X.isCocart_proj hP) h.base
    (fun a => h ≫ X.proj hP a)
    (fun a => by rw [Grothendieck.comp_base, X.proj_base hP]; rfl)).unique
    ⟨rfl, fun _ => rfl⟩ ⟨hb.symm, fun a => (e a).symm⟩

/-- An arrow into a lift is cocartesian when its composites with the entries are. -/
theorem isCocart_of_proj {Z : Grothendieck P} {X : Fam P n} {h : Z ⟶ X.lift hP}
    (hh : ∀ a, IsCocart (h ≫ X.proj hP a)) : IsCocart h :=
  isCocart_of_entries hP (X.proj_base hP) (X.isCocart_proj hP) hh

/-- Arrows into a lift with one component in `K` and equal composites with the entries are
equal. -/
theorem hom_ext_entries {Z : Grothendieck P} {X : Fam P n} {h h' : Z ⟶ X.lift hP}
    (hb : h.base.2 = h'.base.2) (e : ∀ a, h ≫ X.proj hP a = h' ≫ X.proj hP a) : h = h' := by
  refine hom_ext hP (Prod.ext (SegalGamma.hom_ext_segalMorphism fun a => ?_) hb) e
  have h₁ : ∀ k : Z ⟶ X.lift hP, (k ≫ X.proj hP a).base.1 =
      @CategoryStruct.comp SegalGamma _ _ (X.len : ℕ) (1 : ℕ) k.base.1
        (SegalGamma.segalMorphism X.len a) :=
    fun k => congrArg (fun q => CategoryStruct.comp k.base.1 q)
      (congrArg Prod.fst (X.proj_base hP a))
  exact (h₁ h).symm.trans ((congrArg (fun t : Z ⟶ pt P 1 n (X.obj a) => t.base.1) (e a)).trans
    (h₁ h'))

/-- An identification of lifts does not move `K`. -/
theorem eqToHom_base_snd {X Y : Fam P n} (h : X = Y) :
    (eqToHom (congrArg (lift hP) h)).base.2 = (𝟙 n : n ⟶ n) := by
  subst h
  simp
  rfl

/-- An identification of families and the entries. -/
theorem eqToHom_proj {X Y : Fam P n} (h : X = Y) (a : Fin Y.len) :
    eqToHom (congrArg (lift hP) h) ≫ Y.proj hP a =
      X.proj hP (Fin.cast (congrArg Fam.len h.symm) a) ≫
        eqToHom (congrArg (pt P 1 n) (by subst h; rfl)) := by
  subst h
  simp

/-- The total of a family. -/
noncomputable def total (X : Fam P n) : P.obj (((1 : ℕ) : SegalGamma), n) :=
  (P.map (hom₂ (SegalGamma.foldMorphism X.len) (𝟙 n))).toFunctor.obj (X.exists_lift hP).choose

/-- The arrow from a lift to the total. -/
noncomputable def toTotal (X : Fam P n) : X.lift hP ⟶ pt P 1 n (X.total hP) :=
  push _ _

/-- The base of the arrow to the total. -/
theorem toTotal_base (X : Fam P n) :
    (X.toTotal hP).base = hom₂ (SegalGamma.foldMorphism X.len) (𝟙 n) :=
  rfl

/-- The arrow to the total is cocartesian. -/
theorem isCocart_toTotal (X : Fam P n) : IsCocart (X.toTotal hP) :=
  isCocart_push _ _

/-- A base of an arrow of lifts which preserves the fold. -/
def IsFull {X : Fam P n} {Y : Fam P m} (h : X.lift hP ⟶ Y.lift hP) (θ : n ⟶ m) : Prop :=
  @CategoryStruct.comp SegalGamma _ (X.len : ℕ) (Y.len : ℕ) (1 : ℕ) h.base.1
      (SegalGamma.foldMorphism Y.len) = SegalGamma.foldMorphism X.len ∧
    @Eq (n ⟶ m) h.base.2 θ

section OnTotal

variable {X : Fam P n} {Y : Fam P m} {h : X.lift hP ⟶ Y.lift hP} {θ : n ⟶ m}
  (hh : IsFull hP h θ)

/-- The arrow of totals of an arrow of lifts. -/
noncomputable def onTotal : pt P 1 n (X.total hP) ⟶ pt P 1 m (Y.total hP) :=
  factor (X.isCocart_toTotal hP) (h ≫ Y.toTotal hP) (hom₂ (𝟙 _) θ) (by
    rw [Grothendieck.comp_base, toTotal_base, toTotal_base]
    exact Prod.ext (hh.1.trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (hh.2.trans (Category.id_comp _).symm)))

/-- The base of an arrow of totals. -/
theorem onTotal_base : (onTotal hP hh).base = hom₂ (𝟙 _) θ :=
  factor_base _ _ _ _

/-- The arrow of totals after the arrow to the total. -/
@[reassoc]
theorem toTotal_onTotal : X.toTotal hP ≫ onTotal hP hh = h ≫ Y.toTotal hP :=
  comp_factor _ _ _ _

/-- The arrow of totals of a cocartesian arrow is cocartesian. -/
theorem isCocart_onTotal (hc : IsCocart h) : IsCocart (onTotal hP hh) :=
  (X.isCocart_toTotal hP).of_comp (by
    rw [toTotal_onTotal]
    exact hc.comp (Y.isCocart_toTotal hP))

/-- The arrow of totals is unique. -/
theorem onTotal_unique {φ : pt P 1 n (X.total hP) ⟶ pt P 1 m (Y.total hP)}
    (hb : φ.base = hom₂ (𝟙 _) θ) (e : X.toTotal hP ≫ φ = h ≫ Y.toTotal hP) :
    φ = onTotal hP hh :=
  hom_ext_of_isCocart (X.isCocart_toTotal hP) (hb.trans (onTotal_base hP hh).symm)
    (e.trans (toTotal_onTotal hP hh).symm)

end OnTotal

/-- Composites of full arrows are full. -/
theorem IsFull.comp {l : K} {X : Fam P n} {Y : Fam P m} {W : Fam P l}
    {h : X.lift hP ⟶ Y.lift hP} {h' : Y.lift hP ⟶ W.lift hP} {θ : n ⟶ m} {θ' : m ⟶ l}
    (hh : IsFull hP h θ) (hh' : IsFull hP h' θ') : IsFull hP (h ≫ h') (θ ≫ θ') :=
  ⟨(Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp h.base.1) hh'.1).trans hh.1),
    congrArg₂ (· ≫ ·) hh.2 hh'.2⟩

/-- Arrows of totals compose. -/
theorem onTotal_comp {l : K} {X : Fam P n} {Y : Fam P m} {W : Fam P l}
    {h : X.lift hP ⟶ Y.lift hP} {h' : Y.lift hP ⟶ W.lift hP} {θ : n ⟶ m} {θ' : m ⟶ l}
    (hh : IsFull hP h θ) (hh' : IsFull hP h' θ') :
    onTotal hP hh ≫ onTotal hP hh' = onTotal hP (hh.comp hP hh') := by
  refine onTotal_unique hP _ ?_ ?_
  · rw [Grothendieck.comp_base, onTotal_base, onTotal_base]
    exact Prod.ext (Category.id_comp _) rfl
  · rw [toTotal_onTotal_assoc, toTotal_onTotal, Category.assoc]

end Fam

end HigherCat.GammaFibred
