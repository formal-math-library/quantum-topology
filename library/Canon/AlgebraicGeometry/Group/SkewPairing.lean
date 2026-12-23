import Canon.AlgebraicGeometry.FunctorOfPoints.Scheme
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.RingHom.FaithfullyFlat

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- The Weil restriction `Y^X`: on an `R`-algebra `A`, the set `Hom(X_A, Y)` of natural families
`X(B) → Y(B)` indexed by the `A`-algebras `(B, s : A ⟶ B)`, functorial in `A` by restriction.
See more: hopkins-lurie-ambidexterity, Notation 3.2.10, p. 72.
Catalogue: ht-not-weil-restriction-of-scalars. -/
def weilRestrictionHom (X Y : CommAlgCat.{u} R ⥤ Type u) : CommAlgCat.{u} R ⥤ Type (u + 1) where
  obj A := {φ : ∀ B : CommAlgCat.{u} R, (A ⟶ B) → X.obj B → Y.obj B //
    ∀ (B B' : CommAlgCat.{u} R) (s : A ⟶ B) (f : B ⟶ B') (x : X.obj B),
      φ B' (s ≫ f) (X.map f x) = Y.map f (φ B s x)}
  map g := TypeCat.ofHom fun φ => ⟨fun B s => φ.1 B (g ≫ s), fun B B' s f x => by
    show φ.1 B' (g ≫ s ≫ f) (X.map f x) = Y.map f (φ.1 B (g ≫ s) x)
    rw [← Category.assoc]; exact φ.2 B B' (g ≫ s) f x⟩
  map_id A := by ext φ B s x; exact congrArg (fun t => φ.1 B t x) (Category.id_comp s)
  map_comp g h := by ext φ B s x; exact congrArg (fun t => φ.1 B t x) (Category.assoc g h s)

/-- Families `X(B) → Bˣ` indexed by the `A`-algebras `(B, s)`, with the pointwise group law.
See more: hopkins-lurie-ambidexterity, Notation 3.2.2, p. 69.
Catalogue: ht-not-group-scheme-of-maps-from-g-to-g-m-and-its-coboundary-map. -/
abbrev GmFamily (X : CommAlgCat.{u} R ⥤ Type u) (A : CommAlgCat.{u} R) : Type (u + 1) :=
  ∀ B : CommAlgCat.{u} R, (A ⟶ B) → X.obj B → Bˣ

/-- The group `(G_m)^X(A)` of maps `X_A → G_m`: the natural `G_m`-valued families.
See more: hopkins-lurie-ambidexterity, Notation 3.2.2, p. 69.
Catalogue: ht-not-group-scheme-of-maps-from-g-to-g-m-and-its-coboundary-map. -/
def gmMaps (X : CommAlgCat.{u} R ⥤ Type u) (A : CommAlgCat.{u} R) : Subgroup (GmFamily X A) where
  carrier := {φ | ∀ (B B' : CommAlgCat.{u} R) (s : A ⟶ B) (f : B ⟶ B') (x : X.obj B),
    φ B' (s ≫ f) (X.map f x) = Units.map (f.hom : B →* B') (φ B s x)}
  mul_mem' {φ ψ} hφ hψ B B' s f x := by simp only [Pi.mul_apply, hφ B B' s f x, hψ B B' s f x,
    map_mul]
  one_mem' B B' s f x := by simp only [Pi.one_apply, map_one]
  inv_mem' {φ} hφ B B' s f x := by simp only [Pi.inv_apply, hφ B B' s f x, map_inv]

/-- Restriction of families along `g : A ⟶ A'`: an `A'`-algebra `(B, s)` is the `A`-algebra
`(B, g ≫ s)`.
See more: hopkins-lurie-ambidexterity, Notation 3.2.2, p. 69.
Catalogue: ht-not-group-scheme-of-maps-from-g-to-g-m-and-its-coboundary-map. -/
def GmFamily.restrict (X : CommAlgCat.{u} R ⥤ Type u) {A A' : CommAlgCat.{u} R} (g : A ⟶ A') :
    GmFamily X A →* GmFamily X A' where
  toFun φ B s := φ B (g ≫ s)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The functor `CAlg_R → Ab` of a family of subgroups of `gmMaps X A` stable under restriction.
See more: hopkins-lurie-ambidexterity, Definition 3.2.1, p. 69.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
def gmMapsFunctor (X : CommAlgCat.{u} R ⥤ Type u) (S : ∀ A, Subgroup (GmFamily X A))
    (hle : ∀ A, S A ≤ gmMaps X A) (hS : ∀ (A A' : CommAlgCat.{u} R) (g : A ⟶ A') (φ : GmFamily X A),
      φ ∈ S A → GmFamily.restrict X g φ ∈ gmMaps X A' → GmFamily.restrict X g φ ∈ S A') :
    CommAlgCat.{u} R ⥤ CommGrpCat.{u + 1} where
  obj A := CommGrpCat.of (S A)
  map g := CommGrpCat.ofHom (((GmFamily.restrict X g).comp (S _).subtype).codRestrict (S _)
    fun φ => hS _ _ g φ φ.2 fun B B' s f x => by
      show φ.1 B' (g ≫ s ≫ f) (X.map f x) = Units.map _ (φ.1 B (g ≫ s) x)
      rw [← Category.assoc]; exact hle _ φ.2 B B' (g ≫ s) f x)
  map_id A := CommGrpCat.ext fun φ => Subtype.ext (funext fun B => funext fun s =>
    congrArg (φ.1 B) (Category.id_comp s))
  map_comp g h := CommGrpCat.ext fun φ => Subtype.ext (funext fun B => funext fun s =>
    congrArg (φ.1 B) (Category.assoc g h s))

/-- The `R`-functor `G^d : B ↦ G(B)^d` of `d`-tuples of points of `G`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.9, p. 72.
Catalogue: ht-def-group-scheme-skew-g-d-of-skew-symmetric-multilinear-forms-on. -/
abbrev power (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) (d : ℕ) : CommAlgCat.{u} R ⥤ Type u where
  obj A := Fin d → G.obj A
  map f := TypeCat.ofHom fun x i => G.map f (x i)
  map_id A := by
    ext x i; show G.map (𝟙 A) (x i) = x i
    simp only [CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
  map_comp f g := by
    ext x i; show G.map (f ≫ g) (x i) = G.map g (G.map f (x i))
    simp only [CategoryTheory.Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
      Function.comp_apply]

/-- `G^d` acts on a tuple entrywise: `(f_* x)_i = f_*(x_i)`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.9, p. 72.
Catalogue: ht-def-group-scheme-skew-g-d-of-skew-symmetric-multilinear-forms-on. -/
@[simp] lemma power_map_apply (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) (d : ℕ)
    {A B : CommAlgCat.{u} R} (f : A ⟶ B) (x : Fin d → G.obj A) (i : Fin d) :
    (power G d).map f x i = G.map f (x i) := rfl

variable (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) {A : CommAlgCat.{u} R}

/-- A map `b : G_A^d → G_m` is multilinear: `b(…, y + z, …) = b(…, y, …) b(…, z, …)` in each slot.
See more: hopkins-lurie-ambidexterity, Definition 3.2.9, p. 72.
See more: lurie-ec3, Notation 4.4.11, p. 109.
Catalogue: ht-def-group-scheme-skew-g-d-of-skew-symmetric-multilinear-forms-on. -/
def IsMultilinear {d : ℕ} (b : GmFamily (power G d) A) : Prop :=
  ∀ (B : CommAlgCat.{u} R) (s : A ⟶ B) (x : Fin d → G.obj B) (i : Fin d) (y z : G.obj B),
    b B s (Function.update x i (y + z)) =
      b B s (Function.update x i y) * b B s (Function.update x i z)

/-- A map `c : G_A × G_A → G_m` is bilinear: `c(x, y + z) = c(x, y) c(x, z)` and
`c(x + y, z) = c(x, z) c(y, z)`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.1, p. 69.
Catalogue: ht-def-bilinear-skew-symmetric-and-2-cocycle-maps-on-a-group-scheme. -/
def IsBilinear (c : GmFamily (power G 2) A) : Prop :=
  ∀ (B : CommAlgCat.{u} R) (s : A ⟶ B) (x y z : G.obj B),
    c B s ![x, y + z] = c B s ![x, y] * c B s ![x, z] ∧
      c B s ![x + y, z] = c B s ![x, z] * c B s ![y, z]

/-- A map `b : G_A^d → G_m` is skew-symmetric: multilinear, and swapping two adjacent entries
inverts the value. For `d = 2` this is `b(x, y) = b(y, x)⁻¹` with `b` bilinear.
See more: hopkins-lurie-ambidexterity, Definition 3.2.9, p. 72.
See more: hopkins-lurie-ambidexterity, Definition 3.2.1, p. 69.
See more: lurie-ec3, Notation 4.4.11, p. 109.
Catalogue: ht-def-bilinear-skew-symmetric-and-2-cocycle-maps-on-a-group-scheme. -/
def IsSkewSymmetric {d : ℕ} (b : GmFamily (power G d) A) : Prop :=
  IsMultilinear G b ∧ ∀ (B : CommAlgCat.{u} R) (s : A ⟶ B) (x : Fin d → G.obj B) (i j : Fin d),
    (j : ℕ) = i + 1 → b B s (x ∘ Equiv.swap i j) = (b B s x)⁻¹

/-- A map `c : G_A × G_A → G_m` is a 2-cocycle: `c(x, y) c(x + y, z) = c(x, y + z) c(y, z)`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.1, p. 69.
Catalogue: ht-def-bilinear-skew-symmetric-and-2-cocycle-maps-on-a-group-scheme. -/
def IsCocycle (c : GmFamily (power G 2) A) : Prop :=
  ∀ (B : CommAlgCat.{u} R) (s : A ⟶ B) (x y z : G.obj B),
    c B s ![x, y] * c B s ![x + y, z] = c B s ![x, y + z] * c B s ![y, z]

/-- A symmetric 2-cocycle: a 2-cocycle with `c(x, y) = c(y, x)`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.1, p. 69.
Catalogue: ht-def-bilinear-skew-symmetric-and-2-cocycle-maps-on-a-group-scheme. -/
def IsSymmetricCocycle (c : GmFamily (power G 2) A) : Prop :=
  IsCocycle G c ∧
    ∀ (B : CommAlgCat.{u} R) (s : A ⟶ B) (x y : G.obj B), c B s ![x, y] = c B s ![y, x]

/-- `Skew_G^(d)(A)`: the group of skew-symmetric maps `G_A^d → G_m`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.9, p. 72.
See more: lurie-ec3, Notation 4.4.11, p. 109.
Catalogue: ht-def-group-scheme-skew-g-d-of-skew-symmetric-multilinear-forms-on. -/
def skewSubgroup (d : ℕ) (A : CommAlgCat.{u} R) : Subgroup (GmFamily (power G d) A) where
  carrier := {b | b ∈ gmMaps (power G d) A ∧ IsSkewSymmetric G b}
  mul_mem' {b b'} h h' := ⟨mul_mem h.1 h'.1, fun B s x i y z => by
      simp only [Pi.mul_apply]; rw [h.2.1 B s x i y z, h'.2.1 B s x i y z, mul_mul_mul_comm],
    fun B s x i j hij => by simp only [Pi.mul_apply]; rw [h.2.2 B s x i j hij,
      h'.2.2 B s x i j hij, mul_inv]⟩
  one_mem' := ⟨one_mem _, fun _ _ _ _ _ _ => by simp only [Pi.one_apply, mul_one],
    fun _ _ _ _ _ _ => by simp only [Pi.one_apply, inv_one]⟩
  inv_mem' {b} h := ⟨inv_mem h.1, fun B s x i y z => by
      simp only [Pi.inv_apply]; rw [h.2.1 B s x i y z, mul_inv],
    fun B s x i j hij => by simp only [Pi.inv_apply]; rw [h.2.2 B s x i j hij]⟩

/-- The group `CoCyc_G(A)` of 2-cocycles `G_A × G_A → G_m`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.1, p. 69.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
def cocycleSubgroup (A : CommAlgCat.{u} R) : Subgroup (GmFamily (power G 2) A) where
  carrier := {c | c ∈ gmMaps (power G 2) A ∧ IsCocycle G c}
  mul_mem' {c c'} h h' := ⟨mul_mem h.1 h'.1, fun B s x y z => by
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm, h.2 B s x y z, h'.2 B s x y z, mul_mul_mul_comm]⟩
  one_mem' := ⟨one_mem _, fun _ _ _ _ _ => by simp only [Pi.one_apply]⟩
  inv_mem' {c} h := ⟨inv_mem h.1, fun B s x y z => by
    simp only [Pi.inv_apply]; rw [← mul_inv, h.2 B s x y z, mul_inv]⟩

/-- The group `CoCyc_G^s(A)` of symmetric 2-cocycles `G_A × G_A → G_m`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.1, p. 69.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
def symmetricCocycleSubgroup (A : CommAlgCat.{u} R) : Subgroup (GmFamily (power G 2) A) where
  carrier := {c | c ∈ cocycleSubgroup G A ∧ ∀ (B : CommAlgCat.{u} R) (s : A ⟶ B) (x y : G.obj B),
    c B s ![x, y] = c B s ![y, x]}
  mul_mem' {c c'} h h' := ⟨mul_mem h.1 h'.1, fun B s x y => by
    simp only [Pi.mul_apply]; rw [h.2 B s x y, h'.2 B s x y]⟩
  one_mem' := ⟨one_mem _, fun _ _ _ _ => by simp only [Pi.one_apply]⟩
  inv_mem' {c} h := ⟨inv_mem h.1, fun B s x y => by simp only [Pi.inv_apply]; rw [h.2 B s x y]⟩

/-- The group scheme `G_m^G`: `A ↦` maps of `A`-schemes `G_A → G_m`.
See more: hopkins-lurie-ambidexterity, Notation 3.2.2, p. 69.
Catalogue: ht-not-group-scheme-of-maps-from-g-to-g-m-and-its-coboundary-map. -/
def mapsToGm : CommAlgCat.{u} R ⥤ CommGrpCat.{u + 1} :=
  gmMapsFunctor (G ⋙ forget AddCommGrpCat) (gmMaps _) (fun _ => le_rfl) fun _ _ _ _ _ h => h

/-- The group scheme `Skew_G^(d)` of skew-symmetric maps `G^d → G_m`, as a functor `CAlg_R → Ab`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.9, p. 72.
See more: lurie-ec3, Notation 4.4.11, p. 109.
Catalogue: ht-def-group-scheme-skew-g-d-of-skew-symmetric-multilinear-forms-on. -/
def skew (d : ℕ) : CommAlgCat.{u} R ⥤ CommGrpCat.{u + 1} :=
  gmMapsFunctor (power G d) (skewSubgroup G d) (fun _ _ h => h.1) fun _ _ g _ h hn =>
    ⟨hn, fun B s => h.2.1 B (g ≫ s), fun B s => h.2.2 B (g ≫ s)⟩

/-- The group scheme `CoCyc_G` of 2-cocycles `G × G → G_m`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.1, p. 69.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
def cocycles : CommAlgCat.{u} R ⥤ CommGrpCat.{u + 1} :=
  gmMapsFunctor (power G 2) (cocycleSubgroup G) (fun _ _ h => h.1) fun _ _ g _ h hn =>
    ⟨hn, fun B s => h.2 B (g ≫ s)⟩

/-- The group scheme `CoCyc_G^s` of symmetric 2-cocycles `G × G → G_m`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.1, p. 69.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
def symmetricCocycles : CommAlgCat.{u} R ⥤ CommGrpCat.{u + 1} :=
  gmMapsFunctor (power G 2) (symmetricCocycleSubgroup G) (fun _ _ h => h.1.1) fun _ _ g _ h hn =>
    ⟨⟨hn, fun B s => h.1.2 B (g ≫ s)⟩, fun B s => h.2 B (g ≫ s)⟩

/-- The inclusion `CoCyc_G^s → CoCyc_G`, the first map of the exact sequence
`0 → CoCyc_G^s → CoCyc_G → Skew_G^(2)`: levelwise the inclusion of subgroups.
See more: hopkins-lurie-ambidexterity, Definition 3.2.1, p. 69.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
def symmetricCocyclesToCocycles : symmetricCocycles G ⟶ cocycles G where
  app _ := CommGrpCat.ofHom (Subgroup.inclusion fun _ h => h.1)
  naturality _ _ _ := rfl

/-- The antisymmetrisation `CoCyc_G → Skew_G^(2)`, `c ↦ ((x, y) ↦ c(x, y) c(y, x)⁻¹)`, the map of
the exact sequence `0 → CoCyc_G^s → CoCyc_G → Skew_G^(2)`. Its value on a cocycle is skew-symmetric
and bilinear by the cocycle identity.
See more: hopkins-lurie-ambidexterity, Definition 3.2.1, p. 69.
Catalogue: ht-con-group-schemes-of-cocycles-symmetric-cocycles-and-skew-symmet. -/
def cocyclesToSkew : cocycles G ⟶ skew G 2 where
  app A := CommGrpCat.ofHom
    { toFun := fun c => ⟨fun B s x => c.1 B s x * (c.1 B s (x ∘ Equiv.swap 0 1))⁻¹, by
        have sw : ∀ (B : CommAlgCat.{u} R) (v w : G.obj B),
            (![v, w] ∘ Equiv.swap 0 1 : Fin 2 → G.obj B) = ![w, v] := fun B v w => by
          ext k; fin_cases k <;> rfl
        have key : ∀ (B : CommAlgCat.{u} R) (s : A ⟶ B) (a b w : G.obj B),
            c.1 B s ![a + b, w] * (c.1 B s ![w, a + b])⁻¹ =
              c.1 B s ![a, w] * (c.1 B s ![w, a])⁻¹ * (c.1 B s ![b, w] * (c.1 B s ![w, b])⁻¹) :=
          fun B s a b w => by
            have h1 := c.2.2 B s a b w
            have h2 := c.2.2 B s a w b
            have h3 := c.2.2 B s w a b
            rw [add_comm w b] at h2; rw [add_comm w a] at h3
            rw [eq_inv_mul_of_mul_eq h1, eq_mul_inv_of_mul_eq h3.symm, eq_mul_inv_of_mul_eq h2.symm]
            apply Additive.ofMul.injective
            simp only [ofMul_mul, ofMul_inv]
            abel
        refine ⟨fun B B' s f x => ?_, fun B s x i y z => ?_, fun B s x i j hij => ?_⟩
        · show c.1 B' (s ≫ f) ((power G 2).map f x) *
              (c.1 B' (s ≫ f) ((power G 2).map f (x ∘ Equiv.swap 0 1)))⁻¹ =
            Units.map (f.hom : B →* B') (c.1 B s x * (c.1 B s (x ∘ Equiv.swap 0 1))⁻¹)
          rw [c.2.1 B B' s f x, c.2.1 B B' s f, map_mul, map_inv]
        · fin_cases i
          · have e : ∀ v, Function.update x 0 v = ![v, x 1] := fun v => by
              ext k; fin_cases k <;> rfl
            simp only [Fin.zero_eta, e, sw]
            exact key B s y z (x 1)
          · have e : ∀ v, Function.update x 1 v = ![x 0, v] := fun v => by
              ext k; fin_cases k <;> rfl
            simp only [Fin.mk_one, e, sw]
            rw [← inv_inj, mul_inv_rev, inv_inv, key B s y z (x 0)]
            simp only [mul_inv_rev, inv_inv]
            exact mul_comm _ _
        · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
            have := j.isLt; constructor <;> ext <;> simp only [Fin.val_zero, Fin.val_one] <;> omega
          have e : (x ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = x := by
            ext k; simp only [Function.comp_apply, Equiv.swap_apply_self]
          simp only [e, mul_inv_rev, inv_inv]⟩
      map_one' := Subtype.ext (funext fun B => funext fun s => funext fun x => by
        show (1 : Bˣ) * 1⁻¹ = 1; rw [inv_one, mul_one])
      map_mul' c c' := Subtype.ext (funext fun B => funext fun s => funext fun x => by
        show c.1 B s x * c'.1 B s x * (c.1 B s (x ∘ Equiv.swap 0 1) *
          c'.1 B s (x ∘ Equiv.swap 0 1))⁻¹ = c.1 B s x * (c.1 B s (x ∘ Equiv.swap 0 1))⁻¹ *
            (c'.1 B s x * (c'.1 B s (x ∘ Equiv.swap 0 1))⁻¹)
        rw [mul_inv, mul_mul_mul_comm]) }
  naturality _ _ _ := rfl

/-- The coboundary `G_m^G → CoCyc_G^s`, `λ ↦ ((x, y) ↦ λ(x + y) λ(x)⁻¹ λ(y)⁻¹)`.
See more: hopkins-lurie-ambidexterity, Notation 3.2.2, p. 69.
Catalogue: ht-not-group-scheme-of-maps-from-g-to-g-m-and-its-coboundary-map. -/
def coboundary : mapsToGm G ⟶ symmetricCocycles G where
  app A := CommGrpCat.ofHom
    { toFun := fun l => ⟨fun B s x => l.1 B s (x 0 + x 1) / (l.1 B s (x 0) * l.1 B s (x 1)),
        ⟨⟨fun B B' s f x => by
          have h : ∀ v : G.obj B, l.1 B' (s ≫ f) (G.map f v) = Units.map _ (l.1 B s v) :=
            l.2 B B' s f
          show l.1 B' (s ≫ f) (G.map f (x 0) + G.map f (x 1)) / (l.1 B' (s ≫ f) (G.map f (x 0)) *
            l.1 B' (s ≫ f) (G.map f (x 1))) = Units.map _ (l.1 B s (x 0 + x 1) /
              (l.1 B s (x 0) * l.1 B s (x 1)))
          rw [← map_add, h, h, h, map_div, map_mul],
        fun B s x y z => by
          show l.1 B s (x + y) / (l.1 B s x * l.1 B s y) * (l.1 B s (x + y + z) /
            (l.1 B s (x + y) * l.1 B s z)) = l.1 B s (x + (y + z)) / (l.1 B s x * l.1 B s (y + z)) *
              (l.1 B s (y + z) / (l.1 B s y * l.1 B s z))
          rw [show l.1 B s (x + y + z) = l.1 B s (x + (y + z)) from congrArg _ (add_assoc x y z),
            div_mul_div_comm, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]; ac_rfl⟩,
        fun B s x y => by
          show l.1 B s (x + y) / (l.1 B s x * l.1 B s y) = l.1 B s (y + x) / (l.1 B s y * l.1 B s x)
          rw [add_comm, mul_comm]⟩⟩
      map_one' := Subtype.ext (funext fun B => funext fun s => funext fun x => by
        show (1 : Bˣ) / (1 * 1) = 1; rw [mul_one, div_one])
      map_mul' l l' := Subtype.ext (funext fun B => funext fun s => funext fun x => by
        show l.1 B s (x 0 + x 1) * l'.1 B s (x 0 + x 1) / (l.1 B s (x 0) * l'.1 B s (x 0) *
          (l.1 B s (x 1) * l'.1 B s (x 1))) = l.1 B s (x 0 + x 1) / (l.1 B s (x 0) * l.1 B s (x 1))
            * (l'.1 B s (x 0 + x 1) / (l'.1 B s (x 0) * l'.1 B s (x 1)))
        rw [mul_mul_mul_comm (l.1 B s (x 0)), mul_div_mul_comm]) }
  naturality A A' g := CommGrpCat.ext fun l => Subtype.ext (funext fun B => funext fun s =>
    funext fun x => show l.1 B (g ≫ s) (x 0 + x 1) / (l.1 B (g ≫ s) (x 0) * l.1 B (g ≫ s) (x 1)) =
      l.1 B (g ≫ s) (x 0 + x 1) / (l.1 B (g ≫ s) (x 0) * l.1 B (g ≫ s) (x 1)) from rfl)

/-- An `n`-torsion factorization `G →q G₀ →j G` of multiplication by `n`, with `q`
fppf-locally surjective (each point of `G₀` lifts to `G` after a faithfully flat, finitely
presented extension) and `j` a closed immersion (injective, with closed image).
Any `n : ℕ` is allowed, `n = 0` included. At `n = 0`, `j (q x) = 0 • x = 0 = j 0`, so
`j_injective` forces `q = 0`. Statements that need `n > 0` must assume it.
See more: hopkins-lurie-ambidexterity, Construction 3.3.6, p. 78.
Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization. -/
structure TorsionFactorization (G₀ : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) (n : ℕ) where
  /-- The map `q : G → G₀`, fppf-locally surjective by `q_locallySurjective`. -/
  q : G ⟶ G₀
  /-- The closed immersion `j : G₀ → G`. -/
  j : G₀ ⟶ G
  j_q (A : CommAlgCat.{u} R) (x : G.obj A) : j.app A (q.app A x) = n • x
  q_locallySurjective (A : CommAlgCat.{u} R) (y : G₀.obj A) : ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B),
    (f.hom : A →+* B).FaithfullyFlat ∧ (f.hom : A →+* B).FinitePresentation ∧
      ∃ x, q.app B x = G₀.map f y
  j_injective (A : CommAlgCat.{u} R) : Function.Injective (j.app A)
  range_j_isClosed (B : CommAlgCat.{u} R) (x : coyoneda.obj (op B) ⟶ G ⋙ forget AddCommGrpCat) :
    ∃ I : Ideal B, (Subfunctor.range (Functor.whiskerRight j (forget AddCommGrpCat))).preimage x =
      zariskiClosed I

variable {G} in
/-- The map `ψ_n : Skew_G^(d) → Skew_{G₀}^(d)` of an `n`-torsion factorization, characterised by
`ψ_n(b)(q(x₁), …, q(x_d)) = b(x₁, …, x_d)^n`.
Any `d : ℕ` and `n : ℕ` are allowed. At `d = 0` the law says that `ψ_n(b)` at the empty tuple
is `b^n` at the empty tuple, a unit. At `n = 0` the law only says that `ψ_n(b)` is `1` at tuples
of points `q(x)`, all of which are `0`. Later statements, such as exactness, must carry
`n > 0` and `d ≥ 1`.
See more: hopkins-lurie-ambidexterity, Construction 3.3.6, p. 78.
Catalogue: ht-con-induced-map-n-on-skew-d-from-an-n-torsion-factorization. -/
structure TorsionFactorization.SkewMap {G₀ : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}} {n : ℕ}
    (φ : TorsionFactorization G G₀ n) (d : ℕ) where
  /-- The natural transformation `ψ_n`. -/
  toHom : skew G d ⟶ skew G₀ d
  toHom_apply (A : CommAlgCat.{u} R) (b : (skew G d).obj A) (B : CommAlgCat.{u} R) (s : A ⟶ B)
    (x : Fin d → G.obj B) : ((toHom.app A) b).1 B s (fun i => φ.q.app B (x i)) = b.1 B s x ^ n

end AlgebraicGeometry.FunctorOfPoints
