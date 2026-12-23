import Canon.AlgebraicGeometry.Stack.BunG.PicardFunctor
import Canon.AlgebraicTopology.Spectrum.GammaSpace.KTheory

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace PicardFunctorSanity

/-- `μ₃`. -/
abbrev μ₃ := Multiplicative (ZMod 3)

/-- `μ₂`. -/
abbrev μ₂ := Multiplicative (ZMod 2)

/-- `μ₄`. -/
abbrev μ₄ := Multiplicative (ZMod 4)

/-- The object `k` of `P(K•)`. -/
def dObj {K₁ K₀ : Type} [CommGroup K₁] [CommGroup K₀] (d : K₁ →* K₀) (k : K₀) :
    DelignePicardCategory d :=
  ⟨k⟩

/-- `Hom(k, k') ≠ ∅` iff `k' = d(κ) k` for some `κ ∈ K⁻¹`: `π₀ P(K•) = coker d`. Catches an
action of `K⁻¹` on `K⁰` not through `d` (trivial, or by `d(κ)⁻¹`).
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
theorem deligne_nonempty_hom_iff {K₁ K₀ : Type} [CommGroup K₁] [CommGroup K₀] (d : K₁ →* K₀)
    (a b : K₀) : Nonempty (dObj d a ⟶ dObj d b) ↔ ∃ κ, d κ * a = b :=
  ⟨fun ⟨f⟩ => ⟨f.1, f.2⟩, fun ⟨κ, h⟩ => ⟨⟨κ, h⟩⟩⟩

/-- `κ` is an automorphism of `k` iff `κ ∈ ker d`: `Aut = ker d`. Catches morphisms `K⁻¹` with
no condition (`Aut = K⁻¹`).
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
theorem deligne_aut_iff_ker {K₁ K₀ : Type} [CommGroup K₁] [CommGroup K₀] (d : K₁ →* K₀) (a : K₀)
    (κ : K₁) : (∃ f : dObj d a ⟶ dObj d a, f.1 = κ) ↔ κ ∈ d.ker :=
  ⟨fun ⟨f, hf⟩ => hf ▸ MonoidHom.mem_ker.2
      (mul_right_cancel ((f.2 : d f.1 * a = a).trans (one_mul a).symm)),
    fun h => ⟨⟨κ, show d κ * a = a by rw [MonoidHom.mem_ker.1 h, one_mul]⟩, rfl⟩⟩

/-- For `d = id` on `μ₂` the objects `1`, `-1` are isomorphic (`coker d = 0`). Catches the
trivial action (`P(K•)` discrete, `π₀ = K⁰`).
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
theorem deligne_id_connected :
    Nonempty (dObj (MonoidHom.id μ₂) 1 ⟶ dObj (MonoidHom.id μ₂) (Multiplicative.ofAdd 1)) :=
  (deligne_nonempty_hom_iff _ _ _).2 ⟨Multiplicative.ofAdd 1, mul_one _⟩

/-- For `d = 1` on `μ₂` the objects `1`, `-1` are not isomorphic (`coker d = μ₂`). Catches
`Hom = K⁻¹` between any two objects (a single-object groupoid).
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
theorem deligne_zero_disconnected :
    IsEmpty (dObj (1 : μ₂ →* μ₂) 1 ⟶ dObj (1 : μ₂ →* μ₂) (Multiplicative.ofAdd 1)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨κ, h⟩ := (deligne_nonempty_hom_iff _ _ _).1 ⟨f⟩
  rw [MonoidHom.one_apply, one_mul] at h
  exact absurd h (by decide)

/-- `P(K•)` is Canon's `PicardCategory (MonoidHom.toAdditive d)` (ht-con-picard-category),
written multiplicatively: the identity on objects and on morphisms `κ`.
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
def delignePicardCategoryEquiv {K₁ K₀ : Type} [CommGroup K₁] [CommGroup K₀] (d : K₁ →* K₀) :
    DelignePicardCategory d ≌ PicardCategory (MonoidHom.toAdditive d) where
  functor :=
    { obj a := ⟨Additive.ofMul a.as⟩
      map {a b} f := ⟨Additive.ofMul f.1, show a.as * d f.1 = b.as from (mul_comm _ _).trans f.2⟩
      map_id _ := rfl
      map_comp f g := Subtype.ext (mul_comm g.1 f.1) }
  inverse :=
    { obj a := ⟨Additive.toMul a.as⟩
      map {a b} f := ⟨Additive.toMul f.1, (mul_comm _ _).trans f.2⟩
      map_id _ := rfl
      map_comp f g := Subtype.ext (mul_comm (Additive.toMul g.1) (Additive.toMul f.1)).symm }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
  functor_unitIso_comp _ := Subtype.ext (add_zero 0)

/-- The tensor product of `P(K•)` is that of `PicardCategory.tensor` on objects: `k ⊗ k' = k k'`.
Catches a tensor product not by multiplication in `K⁰`.
Catalogue: rt-con-identification-tors-gerbes-deligne-picard-categories-p-p. -/
theorem deligne_tensor_obj {K₁ K₀ : Type} [CommGroup K₁] [CommGroup K₀] (d : K₁ →* K₀)
    (a b : DelignePicardCategory d) :
    (delignePicardCategoryEquiv d).functor.obj (a ⊗ b) =
      (PicardCategory.tensor (MonoidHom.toAdditive d)).obj
        ((delignePicardCategoryEquiv d).functor.obj a,
          (delignePicardCategoryEquiv d).functor.obj b) :=
  rfl

/-- In `P(1 : 1 → K⁰)` a morphism `a → b` forces `a = b`. -/
theorem trivHom_eq {K₀ : Type} [CommGroup K₀] {a b : DelignePicardCategory (1 : Unit →* K₀)}
    (f : a ⟶ b) : a.as = b.as :=
  (one_mul a.as).symm.trans f.2

/-- `P(1 : 1 → K⁰)` has at most one morphism `a → b`. -/
theorem trivHom_ext {K₀ : Type} [CommGroup K₀] {a b : DelignePicardCategory (1 : Unit →* K₀)}
    (f g : a ⟶ b) : f = g :=
  DelignePicardCategory.hom_ext (Subsingleton.elim _ _)

/-- `α : μ₂ ↪ μ₄`, `-1 ↦ -1`. -/
def alpha : μ₂ →* μ₄ where
  toFun x := Multiplicative.ofAdd (2 * (Multiplicative.toAdd x).val : ZMod 4)
  map_one' := rfl
  map_mul' := by decide

/-- `F = α_* : μ₂tors ⥤ μ₄tors` on `π₀`, i.e. `P(1 → μ₂) ⥤ P(1 → μ₄)`. -/
def alphaPicard :
    PicardFunctor (DelignePicardCategory (1 : Unit →* μ₂)) (DelignePicardCategory (1 : Unit →* μ₄))
    where
  obj a := ⟨alpha a.as⟩
  map f := eqToHom (DelignePicardCategory.ext (congrArg alpha (trivHom_eq f)))
  map_id _ := trivHom_ext _ _
  map_comp _ _ := trivHom_ext _ _
  μIso a b := eqToIso (DelignePicardCategory.ext (map_mul alpha a.as b.as).symm)
  μIso_hom_natural_left _ _ := trivHom_ext _ _
  μIso_hom_natural_right _ _ := trivHom_ext _ _
  associativity _ _ _ := trivHom_ext _ _
  braided _ _ := trivHom_ext _ _

/-- The regular `μ₂tors`-torsor (on `π₀`): `c₂/c₁ = c₂ c₁⁻¹`. -/
def regularTorsor : PicardTorsor (DelignePicardCategory (1 : Unit →* μ₂)) μ₂ where
  nonempty := ⟨1⟩
  act a c := a.as * c
  diff c₁ c₂ := ⟨c₂ * c₁⁻¹⟩
  diffAct a c := eqToIso (DelignePicardCategory.ext (mul_inv_cancel_right a.as c))
  cocycle c₁ c₂ c₃ := eqToIso (DelignePicardCategory.ext
    (show c₃ * c₂⁻¹ * (c₂ * c₁⁻¹) = c₃ * c₁⁻¹ by rw [mul_assoc, inv_mul_cancel_left]))
  unit c := eqToIso (DelignePicardCategory.ext (mul_inv_cancel c).symm)
  cocycle_assoc _ _ _ _ := trivHom_ext _ _
  unit_left _ _ := trivHom_ext _ _
  unit_right _ _ := trivHom_ext _ _

/-- A torsor is non-empty: there is no `A`-torsor on `Θ = ∅` (BD §3.4.6: for some `c`,
`a ↦ a · c` is an equivalence). Catches a `PicardTorsor` all of whose fields are vacuous at `∅`.
Catalogue: rt-con-induced-torsor-b-c-along-picard-functor. -/
theorem picardTorsor_empty_isEmpty (A : Type) [Category A] [MonoidalCategory A] :
    IsEmpty (PicardTorsor A Empty) :=
  ⟨fun C => C.nonempty.elim Empty.elim⟩

/-- `μ₄tors ·_{μ₂tors} C` for the regular torsor `C` along `α_*`. -/
def inducedModel : TorsorTwist (DelignePicardCategory (1 : Unit →* μ₄)) μ₂ :=
  TorsorTwist.induced alphaPicard (eqToIso (DelignePicardCategory.ext (map_one alpha).symm))
    (fun _ => trivHom_ext _ _) (fun _ => trivHom_ext _ _) regularTorsor

/-- `Mor(b₁.c₁, b₂.c₂) ≠ ∅` iff `Mor(b₁, b₂ ⊗ F(c₂/c₁)) ≠ ∅`: the twist is `b ↦ b ⊗ F(c₂/c₁)`,
tensoring on the right. Catches a construction that forgets the twist.
Catalogue: rt-con-induced-torsor-b-c-along-picard-functor. -/
theorem induced_nonempty_hom_iff {A B Θ : Type} [Category A] [MonoidalCategory A]
    [SymmetricCategory A] [Category B] [MonoidalCategory B] [SymmetricCategory B]
    (F : PicardFunctor A B) (ε : 𝟙_ B ≅ F.obj (𝟙_ A))
    (hl : ∀ a, ε.hom ▷ F.obj a ≫ (F.μIso _ a).hom ≫ F.map (λ_ a).hom = (λ_ (F.obj a)).hom)
    (hr : ∀ a, F.obj a ◁ ε.hom ≫ (F.μIso a _).hom ≫ F.map (ρ_ a).hom = (ρ_ (F.obj a)).hom)
    (C : PicardTorsor A Θ) (x y : (TorsorTwist.induced F ε hl hr C).Obj) :
    Nonempty (x ⟶ y) ↔ Nonempty (x.tors ⟶ y.tors ⊗ F.obj (C.diff x.theta y.theta)) :=
  Iff.rfl

/-- `(b ⊗ F(a)).c ≅ b.(a · c)` in `B ·_A C`, through `(a · c)/c ≅ a`. Catches differences
`c/(a · c)` in place of `(a · c)/c` and a construction that forgets the twist.
Catalogue: rt-con-induced-torsor-b-c-along-picard-functor. -/
theorem induced_act_nonempty_hom {A B Θ : Type} [Category A] [MonoidalCategory A]
    [SymmetricCategory A] [Category B] [MonoidalCategory B] [SymmetricCategory B]
    (F : PicardFunctor A B) (ε : 𝟙_ B ≅ F.obj (𝟙_ A))
    (hl : ∀ a, ε.hom ▷ F.obj a ≫ (F.μIso _ a).hom ≫ F.map (λ_ a).hom = (λ_ (F.obj a)).hom)
    (hr : ∀ a, F.obj a ◁ ε.hom ≫ (F.μIso a _).hom ≫ F.map (ρ_ a).hom = (ρ_ (F.obj a)).hom)
    (C : PicardTorsor A Θ) (b : B) (a : A) (c : Θ) :
    Nonempty ((⟨b ⊗ F.obj a, c⟩ : (TorsorTwist.induced F ε hl hr C).Obj) ⟶ ⟨b, C.act a c⟩) :=
  ⟨b ◁ F.map (C.diffAct a c).inv⟩

/-- For `α : μ₂ ↪ μ₄` and the regular torsor, `1.1` and `1.(-1)` are not isomorphic: the twist
`α(-1) = -1 ≠ 1` is non-trivial. Catches a construction that forgets the twist.
Catalogue: rt-con-induced-torsor-b-c-along-picard-functor. -/
theorem induced_isEmpty_hom :
    IsEmpty ((⟨⟨1⟩, 1⟩ : inducedModel.Obj) ⟶ ⟨⟨1⟩, Multiplicative.ofAdd 1⟩) := by
  refine ⟨fun f => ?_⟩
  have h := trivHom_eq (show (⟨1⟩ : DelignePicardCategory (1 : Unit →* μ₄)) ⟶
    ⟨1 * alpha (Multiplicative.ofAdd 1 * 1⁻¹)⟩ from f)
  revert h; decide

/-- `E` acting on itself by left multiplication is an `E`-torsor. -/
theorem isTorsor_regular (E : Type) [Group E] : (Action.ofMulAction E E).IsTorsor :=
  ⟨⟨(1 : E)⟩, fun (x y : E) => ⟨y * x⁻¹, inv_mul_cancel_right y x,
    fun a (ha : a * x = y) => eq_mul_inv_of_mul_eq ha⟩⟩

/-- `F̃` is neutral where `F` is a `G`-set torsor: the regular `E`-torsor lifts `F` along any `π`.
Catches liftings required to be isomorphisms onto `F` (empty unless `π` is bijective).
Catalogue: rt-con-gerbe-f-g-liftings-g-bundle-f-class-c. -/
theorem liftingGerbe_nonempty {E G : Type} [Group E] [Group G] (π : E →* G) (F : Action Type G)
    (hF : F.IsTorsor) : Nonempty (Action.LiftingGerbe π F) := by
  obtain ⟨⟨x₀⟩, -⟩ := hF
  refine ⟨⟨Over.mk ⟨↾(fun e => F.ρ (π e) x₀), fun e => ?_⟩, isTorsor_regular E⟩⟩
  refine ConcreteCategory.hom_ext _ _ fun e' => ?_
  exact congrArg (fun g : F.V ⟶ F.V => g x₀)
    ((congrArg F.ρ (map_mul π e e')).trans (map_mul F.ρ _ _))

/-- Every object of `F̃` has as many points as `Ẽ` (it is an `Ẽ`-torsor): for `π : μ₄ → μ₂` a
lifting of a `μ₂`-torsor has `4` points, so `F` itself, with `μ₄` acting through `π`, is not one.
Catches liftings by arbitrary non-empty `Ẽ`-sets.
Catalogue: rt-con-gerbe-f-g-liftings-g-bundle-f-class-c. -/
theorem liftingGerbe_card {E G : Type} [Group E] [Group G] (π : E →* G) (F : Action Type G)
    (L : Action.LiftingGerbe π F) : Nat.card L.obj.left.V = Nat.card E := by
  obtain ⟨⟨x₀⟩, h⟩ := L.property
  refine (Nat.card_congr (Equiv.ofBijective
    (fun e : E => (fun f : L.obj.left.V ⟶ L.obj.left.V => f x₀) (L.obj.left.ρ e))
    ⟨fun a b hab => (h x₀ _).unique hab rfl, fun y => ?_⟩)).symm
  obtain ⟨a, ha, -⟩ := h x₀ y
  exact ⟨a, ha⟩

/-- The `1`-torsor over the one-object groupoid. -/
def unitTorsor : GroupoidTorsor (Discrete Unit) Unit where
  toFunctor := (Functor.const _).obj (Action.ofMulAction Unit Unit)
  isTorsor _ := ⟨⟨()⟩, fun _ _ => ⟨(), rfl, fun _ _ => rfl⟩⟩

/-- The regular `μ₃`-torsor over the one-object groupoid. -/
def regTorsor : GroupoidTorsor (Discrete Unit) μ₃ where
  toFunctor := (Functor.const _).obj (Action.ofMulAction μ₃ μ₃)
  isTorsor _ := isTorsor_regular μ₃

/-- The datum with `S = {s}` and `H = H_c = 1`. -/
def unitDatum (P M : Type) [CommGroup P] [CommGroup M] :
    PoincareResidueDatum Unit P M Unit Unit where
  res := 1
  coboundary := 1
  poincare := 1
  poincare_coboundary _ _ := by simp
  prod_res _ := by simp
  exists_res _ hπ := ⟨(), funext fun s => by cases s; simpa using hπ.symm⟩
  coboundary_const _ := rfl

/-- The datum exists with `Π = μ∞ = μ₃` on one point (`H = 1`): catches an `exists_res` without
the hypothesis `∏_s π_s = 1` (then `Π^S = Res_S(H) = 1`, forcing `Π = 1`).
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing. -/
theorem extensionDatum_unit_nonempty :
    Nonempty (PoincareResidueDatum Unit μ₃ μ₃ Unit Unit) :=
  ⟨unitDatum μ₃ μ₃⟩

/-- `H → Π^S → Π` is exact: `Res_S(H) = Π^S_1`. Catches a missing `prod_res` or `exists_res`.
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing. -/
theorem range_res {S P M H Hc : Type} [Fintype S] [Nonempty S] [CommGroup P] [CommGroup M]
    [CommGroup H] [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc) :
    Set.range 𝔇.res = residueFibre S 1 := by
  ext π
  constructor
  · rintro ⟨h, rfl⟩
    exact 𝔇.prod_res h
  · exact fun hπ => 𝔇.exists_res π hπ

/-- For `S ≠ ∅` every `Π^S_c` is non-empty: `Π^S → Π` is onto, the `→ Π → 0` of BD §4.1.2. False at
`S = ∅` with `Π = μ₃`, `c ≠ 1` (where `Π^∅_c = ∅`), so it catches a datum over an empty `S`.
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing. -/
theorem residueFibre_nonempty {S P : Type} [Fintype S] [Nonempty S] [CommGroup P] (c : P) :
    (residueFibre S c).Nonempty := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  refine ⟨Pi.mulSingle s₀ c, ?_⟩
  show ∏ s, Pi.mulSingle s₀ c s = c
  rw [Finset.prod_pi_mulSingle', if_pos (Finset.mem_univ s₀)]

/-- `c(F) = ∏_s Res_{s,F}(x)` for every `x ∈ φ_{S,F}`, for any residue map over `Res_S` with
`∏_s Res_s h = 1`: the class does not depend on the chosen point. Catches a class that does, e.g.
residue maps not affine over `Res_S`.
Catalogue: rt-con-gerbe-f-g-liftings-g-bundle-f-class-c. -/
theorem liftingClass_eq_prod {S P H : Type} [Fintype S] [Nonempty S] [CommGroup P] [Group H]
    {B : Type} [Category B] (φ : GroupoidTorsor B H) {res : H →* (S → P)} (r : φ.Residue res)
    (hres : ∀ h, ∏ s, res h s = 1) (b : B) (x : (φ.toFunctor.obj b).V) :
    r.liftingClass hres b = ∏ s, r.toFun b x s := by
  obtain ⟨h, hh, -⟩ := (φ.isTorsor b).2 (φ.isTorsor b).1.some x
  have hh' : (φ.toFunctor.obj b).ρ h (φ.isTorsor b).1.some = x := hh
  show ∏ s, r.toFun b (φ.isTorsor b).1.some s = _
  rw [← hh', r.map_smul]
  simp only [Pi.mul_apply, Finset.prod_mul_distrib, hres, one_mul]

/-- `c(F) = c₀` when `Res_{S,F} ≡ c₀` on `S = {s}`, for `c₀ = ofAdd 1 ∈ μ₃` (not `c₀⁻¹`), and a
residue map with `c(F) ≠ 1` exists. Catches `c(F) = (∏_s Res_s φ)⁻¹` and residue maps
required to have `∏_s Res_s φ = 1`.
Catalogue: rt-con-gerbe-f-g-liftings-g-bundle-f-class-c. -/
theorem exists_residue_liftingClass :
    ∃ r : unitTorsor.Residue (unitDatum μ₃ μ₃).res,
      r.liftingClass (unitDatum μ₃ μ₃).prod_res ⟨()⟩ = Multiplicative.ofAdd 1 :=
  ⟨{ toFun := fun _ _ _ => Multiplicative.ofAdd 1
     map_smul := fun _ _ _ => (one_mul _).symm
     map_hom := fun _ _ => rfl },
    by simp [GroupoidTorsor.Residue.liftingClass]⟩

/-- `H` acts freely on each fibre of `φ_S`. Catches fibres that are only transitive.
Catalogue: rt-con-h-1-torsor-s-f-torsor-s-bung. -/
theorem groupoidTorsor_free {B : Type} [Category B] {H : Type} [Group H] (φ : GroupoidTorsor B H)
    (b : B) (h : H) (x : (φ.toFunctor.obj b).V) (hx : (φ.toFunctor.obj b).ρ h x = x) : h = 1 :=
  ((φ.isTorsor b).2 x x).unique hx
    ((congrArg (fun f : (φ.toFunctor.obj b).V ⟶ (φ.toFunctor.obj b).V => f x)
      (map_one (φ.toFunctor.obj b).ρ)).trans rfl)

/-- A torsor under the trivial group has one point per fibre. Catches fibres that are arbitrary
non-empty `H`-sets.
Catalogue: rt-con-h-1-torsor-s-f-torsor-s-bung. -/
theorem groupoidTorsor_unit_subsingleton {B : Type} [Category B] (φ : GroupoidTorsor B Unit)
    (b : B) (x y : (φ.toFunctor.obj b).V) : x = y := by
  obtain ⟨a, ha, -⟩ := (φ.isTorsor b).2 x y
  rw [← ha]
  exact ((congrArg (fun f : (φ.toFunctor.obj b).V ⟶ (φ.toFunctor.obj b).V => f x)
    (map_one (φ.toFunctor.obj b).ρ)).trans rfl).symm

/-- `Res_S = id : μ₃ → μ₃^{s}`. -/
def resDiag : μ₃ →* (Unit → μ₃) where
  toFun h _ := h
  map_one' := rfl
  map_mul' _ _ := rfl

/-- On the regular `μ₃`-torsor with `Res_S = id`, `Res_{S,F} = id` is affine over `Res_S`.
Catches `Res_{S,F}(hφ) = Res_S(h)⁻¹ Res_{S,F}(φ)` and `∏_s Res_{s,F} = 1`.
Catalogue: rt-con-residue-map-ress-f-s-f-s-image-s-c. -/
theorem residue_regular_nonempty : Nonempty (regTorsor.Residue resDiag) :=
  ⟨{ toFun := fun _ x _ => x
     map_smul := fun _ _ _ => rfl
     map_hom := fun _ _ => rfl }⟩

/-- Non-instance: `x ↦ x⁻¹` is not a residue map over `Res_S = id` (the affine law has sign `+`).
Catalogue: rt-con-residue-map-ress-f-s-f-s-image-s-c. -/
theorem residue_regular_not_inv :
    ¬ ∃ r : regTorsor.Residue resDiag, ∀ x : μ₃, r.toFun ⟨()⟩ x = fun _ => x⁻¹ := by
  rintro ⟨r, hr⟩
  have h := congrFun (r.map_smul ⟨()⟩ (Multiplicative.ofAdd 1) (1 : μ₃)) ()
  have e : (Multiplicative.ofAdd 1 * 1 : μ₃)⁻¹ = Multiplicative.ofAdd 1 * (1 : μ₃)⁻¹ :=
    (congrFun (hr _) ()).symm.trans
      (h.trans (congrArg (Multiplicative.ofAdd 1 * ·) (congrFun (hr 1) ())))
  exact absurd e (by decide)

/-- BD §4.1.3: the image of `Res_{S,F}` is exactly `Π^S_{c(F)}`. Catches `Π^S_c` not depending on
`c` and a wrong-sign `c(F)`.
Catalogue: rt-con-residue-map-ress-f-s-f-s-image-s-c. -/
theorem range_residue {S P M H Hc : Type} [Fintype S] [Nonempty S] [CommGroup P] [CommGroup M]
    [CommGroup H] [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc) {B : Type} [Category B]
    (φ : GroupoidTorsor B H) (r : φ.Residue 𝔇.res) (b : B) :
    Set.range (r.toFun b) = residueFibre S (r.liftingClass 𝔇.prod_res b) := by
  have hc : r.liftingClass 𝔇.prod_res b = ∏ s, r.toFun b (φ.isTorsor b).1.some s := rfl
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = (φ.isTorsor b).1.some := ⟨_, rfl⟩
  rw [← hx₀] at hc
  ext π
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨h, hh, -⟩ := (φ.isTorsor b).2 x₀ x
    have hh' : (φ.toFunctor.obj b).ρ h x₀ = x := hh
    show ∏ s, r.toFun b x s = r.liftingClass 𝔇.prod_res b
    rw [← hh', r.map_smul, hc]
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, 𝔇.prod_res, one_mul]
  · intro hπ
    change ∏ s, π s = r.liftingClass 𝔇.prod_res b at hπ
    obtain ⟨h, hh⟩ := 𝔇.exists_res (π * (r.toFun b x₀)⁻¹) (by
      simp only [Pi.mul_apply, Pi.inv_apply, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hπ,
        ← hc, mul_inv_cancel])
    exact ⟨(φ.toFunctor.obj b).ρ h x₀, by rw [r.map_smul, hh, inv_mul_cancel_right]⟩

/-- On `S = {s}`, `Π^S_c = {c}`: `c = ofAdd 1 ∈ Π^S_{ofAdd 1}` in `μ₃`. Catches
`Π^S_c = Π^S_1`.
Catalogue: rt-con-residue-map-ress-f-s-f-s-image-s-c. -/
theorem mem_residueFibre :
    (fun _ => Multiplicative.ofAdd 1 : Unit → μ₃) ∈ residueFibre Unit (Multiplicative.ofAdd 1) :=
  show (∏ _s : Unit, (Multiplicative.ofAdd 1 : μ₃)) = Multiplicative.ofAdd 1 by decide

/-- On `S = {s}`, `ofAdd 2 ∉ Π^S_{ofAdd 1}` in `μ₃`. Catches `Π^S_c` with `c⁻¹` or all of `Π^S`.
Catalogue: rt-con-residue-map-ress-f-s-f-s-image-s-c. -/
theorem not_mem_residueFibre :
    (fun _ => Multiplicative.ofAdd 2 : Unit → μ₃) ∉ residueFibre Unit (Multiplicative.ofAdd 1) :=
  show ¬ (∏ _s : Unit, (Multiplicative.ofAdd 2 : μ₃)) = Multiplicative.ofAdd 1 by decide

/-- (150), first law: `(hφ, e)_ℓ = (h, cl(E, e))_P (φ, e)_ℓ`. Catches the twist `(h, cl e)_P⁻¹` and a `μ∞`-action not by multiplication.
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing. -/
theorem pairingMap_smul_left {S P M H Hc : Type} [Fintype S] [Nonempty S] [CommGroup P]
    [CommGroup M] [CommGroup H] [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc) {X E : Type}
    [MulAction H X] [MulAction (S → (P →* M)) E] (r : X → S → P) (cl : E → Hc) (x : X) (e : E)
    (h : H) : 𝔇.pairingMap r cl (h • x) e = 𝔇.poincare h (cl e) • 𝔇.pairingMap r cl x e := by
  symm
  apply Quot.sound
  exact ⟨(h, 1), by simp, by simp⟩

/-- (150), second law: `(φ, χe)_ℓ = (Res_{S,F} φ, χ) (φ, e)_ℓ`. Catches a `μ∞`-action not by
multiplication.
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing. -/
theorem pairingMap_smul_right {S P M H Hc : Type} [Fintype S] [Nonempty S] [CommGroup P]
    [CommGroup M] [CommGroup H] [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc) {X E : Type}
    [MulAction H X] [MulAction (S → (P →* M)) E] (r : X → S → P) (cl : E → Hc) (x : X) (e : E)
    (χ : S → (P →* M)) :
    𝔇.pairingMap r cl x (χ • e) = (∏ s, χ s (r x s)) • 𝔇.pairingMap r cl x e := by
  symm
  apply Quot.sound
  exact ⟨(1, χ), by simp, by simp⟩

/-- `Res_S : H¹(𝔾_m, μ₃) = μ₃ → μ₃^{0, ∞}`, `h ↦ (h, h⁻¹)`. -/
def p1Res : μ₃ →* (Fin 2 → μ₃) where
  toFun h := ![h, h⁻¹]
  map_one' := by ext i; fin_cases i <;> simp
  map_mul' a b := by ext i; fin_cases i <;> simp [mul_comm]

/-- `δ : (Π∨)^{0, ∞} → Π∨`, `χ ↦ χ₀ / χ_∞`. -/
def p1Coboundary : (Fin 2 → (μ₃ →* μ₃)) →* (μ₃ →* μ₃) where
  toFun χ := χ 0 * (χ 1)⁻¹
  map_one' := by simp
  map_mul' a b := by simp only [Pi.mul_apply, mul_inv]; exact mul_mul_mul_comm _ _ _ _

/-- `(h, ψ)_P = ψ(h)⁻¹`. -/
def p1Poincare : μ₃ →* (μ₃ →* μ₃) →* μ₃ where
  toFun h :=
    { toFun ψ := (ψ h)⁻¹
      map_one' := by simp
      map_mul' a b := mul_inv (a h) (b h) }
  map_one' := by ext ψ; simp
  map_mul' a b := by
    ext ψ
    show (ψ (a * b))⁻¹ = (ψ a)⁻¹ * (ψ b)⁻¹
    rw [map_mul, mul_inv]

/-- The datum of §4.1 for `X = ℙ¹`, `S = {0, ∞}`, `Π = μ₃`. -/
def p1Datum : PoincareResidueDatum (Fin 2) μ₃ μ₃ μ₃ (μ₃ →* μ₃) where
  res := p1Res
  coboundary := p1Coboundary
  poincare := p1Poincare
  poincare_coboundary h χ := by
    simp [p1Poincare, p1Coboundary, p1Res, Fin.prod_univ_two]
  prod_res h := by simp [p1Res, Fin.prod_univ_two]
  exists_res π hπ := by
    rw [Fin.prod_univ_two] at hπ
    refine ⟨π 0, funext fun i => ?_⟩
    fin_cases i
    · rfl
    · exact (eq_inv_of_mul_eq_one_right hπ).symm
  coboundary_const ψ := mul_inv_cancel ψ

/-- `(Π∨)^S` for `S = {0, ∞}`, `Π = μ₃`. -/
abbrev Ch := Fin 2 → (μ₃ →* μ₃)

/-- `Res_{S,F} = Res_S` on the regular `μ₃`-torsor. -/
def rP1 : μ₃ → Fin 2 → μ₃ := fun x => p1Datum.res x

/-- `ℓ_{S,E,F}` is a torsor: at `ℙ¹`, `S = {0, ∞}`, `Π = μ₃`, with `r` affine over `Res_S` and the
equivariant `cl(e) = δ(e)⁻¹`, `μ∞` acts freely on `(φ, e)_ℓ`. Catches `r` evaluated at `φ` instead
of `hφ` in the relation, which collapses the quotient.
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing. -/
theorem pairing_free (x : μ₃) (e : Ch) (m m' : μ₃)
    (h : m • p1Datum.pairingMap (X := μ₃) (E := Ch) rP1 (fun e => (p1Datum.coboundary e)⁻¹) x e =
      m' • p1Datum.pairingMap (X := μ₃) (E := Ch) rP1 (fun e => (p1Datum.coboundary e)⁻¹) x e) :
    m = m' := by
  let Φ : p1Datum.PairingTorsor μ₃ Ch rP1 (fun e => (p1Datum.coboundary e)⁻¹) → μ₃ :=
    Quot.lift (fun p => p.2 * ∏ s, p.1.2 s (rP1 p.1.1 s)) (by
      rintro ⟨⟨x, e⟩, n⟩ ⟨⟨x', e'⟩, n'⟩ ⟨⟨k, χ⟩, h₁, h₂⟩
      simp only [Prod.mk.injEq] at h₁
      obtain ⟨rfl, rfl⟩ := h₁
      simp only at h₂
      subst h₂
      simp only [rP1, p1Datum, p1Poincare, p1Res, p1Coboundary, Fin.prod_univ_two,
        MonoidHom.coe_mk, OneHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.mul_apply, MonoidHom.mul_apply, smul_eq_mul, map_mul, map_inv,
        mul_inv, inv_inv]
      generalize (e 0) k = a1; generalize (e 1) k = a2; generalize (e 0) x = a3
      generalize (e 1) x = a4; generalize (χ 0) k = b1; generalize (χ 1) k = b2
      generalize (χ 0) x = b3; generalize (χ 1) x = b4
      generalize a2⁻¹ = c2; generalize a4⁻¹ = c4; generalize b2⁻¹ = d2; generalize b4⁻¹ = d4
      ac_rfl)
  have e1 := congrArg Φ h
  simp only [Φ, PoincareResidueDatum.pairingMap] at e1
  exact mul_right_cancel (mul_right_cancel e1)

/-- The class `[t, m]` in `T ×^{G,c} M`. -/
def pmk {G T M : Type} [Mul M] (act : G → T → T) (c : G → T → M) (t : T) (m : M) :
    MulAction.Pushforward act c :=
  Quot.mk _ (t, m)

/-- In `ℓ_{E,e}`: `[hφ, m] = λ_e(h) [φ, m]`, `λ_e(h) = (h, c)_P`. Catches a `μ∞`-action not by
multiplication.
Catalogue: rt-con-reformulation-e-via-pushforward-e-torsor-s. -/
theorem lambdaPushforward_mk_act {S P M H Hc : Type} [Fintype S] [Nonempty S] [CommGroup P]
    [CommGroup M] [CommGroup H] [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc) (c : Hc)
    {T : Type}
    (act : H → T → T) (h : H) (t : T) (m : M) :
    pmk act (fun h _ => 𝔇.poincare h c) (act h t) m =
      𝔇.poincare h c • pmk act (fun h _ => 𝔇.poincare h c) t m := by
  symm
  apply Quot.sound
  exact ⟨h, rfl, rfl⟩

/-- In the `id`-pushforward of the regular `μ₃`-torsor, `[g, 1] ≠ g⁻¹ [1, 1]` for `g = ofAdd 1`
(it is `g [1, 1]`): the twist is `λ(h)`, not `λ(h)⁻¹`. Catches the action by `m²`.
Catalogue: rt-con-reformulation-e-via-pushforward-e-torsor-s. -/
theorem pushforward_sign :
    pmk (fun g t : μ₃ => g * t) (fun g _ => g) (Multiplicative.ofAdd 1 * 1) 1 ≠
      (Multiplicative.ofAdd 1 : μ₃)⁻¹ • pmk (fun g t : μ₃ => g * t) (fun g _ => g) 1 1 := by
  intro h
  have := congrArg (Quot.lift (fun p : μ₃ × μ₃ => p.1 * p.2) fun a b ⟨g, h₁, h₂⟩ => by
      show a.1 * a.2 = b.1 * b.2
      rw [h₂, h₁]
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm :
    MulAction.Pushforward (fun g t : μ₃ => g * t) (fun g _ => g) → μ₃) h
  exact absurd this (by decide)

/-- Pushing along the trivial character gives the trivial torsor: `[t, m] = [t', m'] ⇒ m = m'`.
Catches a relation that does not twist by `c` at all (identifying every `[t, m]`).
Catalogue: rt-con-reformulation-e-via-pushforward-e-torsor-s. -/
theorem pushforward_one_injective {G T M : Type} [CommGroup M] (act : G → T → T) (t t' : T)
    (m m' : M) (h : pmk act (fun _ _ => (1 : M)) t m = pmk act (fun _ _ => (1 : M)) t' m') :
    m = m' :=
  congrArg (Quot.lift (fun p : T × M => p.2) (fun _ _ ⟨_, _, h₂⟩ => h₂.trans (one_mul _)) :
    MulAction.Pushforward act (fun _ _ => (1 : M)) → M) h

/-- `μ∞` acts on the fibre `ℓ_{E,e}(F)` by `m' [φ, m] = [φ, m' m]`. Catches the action by `m'²`.
Catalogue: rt-con-reformulation-e-via-pushforward-e-torsor-s. -/
theorem ellFibre_smul {S P M H Hc : Type} [Fintype S] [Nonempty S] [CommGroup P] [CommGroup M]
    [CommGroup H] [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc) {B : Type} [Category B]
    (φ : GroupoidTorsor B H) (c : Hc) (b : B) (m m' : M) (x : (φ.toFunctor.obj b).V) :
    ((𝔇.ellFibre φ c).obj b).ρ m (Quot.mk _ (x, m')) = Quot.mk _ (x, m * m') :=
  rfl

/-- `ℓ_{E,e}` (the `λ_c`-pushforward of `φ_S`) has `M`-torsor fibres, for every datum: `ℓ` lands in
`μ∞tors(Bun_G)`, not merely in `μ∞`-sets over `Bun_G`. Catches a relation that identifies too
much (non-free fibres) or too little (non-transitive fibres).
Catalogue: rt-con-reformulation-e-via-pushforward-e-torsor-s. -/
theorem ellFibre_isTorsor {S P M H Hc : Type} [Fintype S] [Nonempty S] [CommGroup P]
    [CommGroup M] [CommGroup H] [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc) {B : Type}
    [Category B] (φ : GroupoidTorsor B H) (c : Hc) (b : B) :
    ((𝔇.ellFibre φ c).obj b).IsTorsor := by
  obtain ⟨⟨t₀⟩, hT⟩ := φ.isTorsor b
  let ρ : H → (φ.toFunctor.obj b).V → (φ.toFunctor.obj b).V := fun h x =>
    (φ.toFunctor.obj b).ρ h x
  have hρm : ∀ g h x, ρ (g * h) x = ρ g (ρ h x) := fun g h x =>
    congrArg (fun f : (φ.toFunctor.obj b).V ⟶ (φ.toFunctor.obj b).V => f x)
      (map_mul (φ.toFunctor.obj b).ρ g h)
  let g : (φ.toFunctor.obj b).V → H := fun s => (hT t₀ s).choose
  have hg : ∀ s, ρ (g s) t₀ = s := fun s => (hT t₀ s).choose_spec.1
  have hgu : ∀ s k, ρ k t₀ = s → k = g s := fun s k hk => (hT t₀ s).choose_spec.2 k hk
  let lc : H → M := fun h => 𝔇.poincare h c
  have hlc : ∀ h k, lc (h * k) = lc h * lc k := fun h k => by
    simp only [lc, map_mul, MonoidHom.mul_apply]
  let Ψ : ((𝔇.ellFibre φ c).obj b).V → M :=
    Quot.lift (fun p => lc (g p.1) * p.2) (by
      rintro ⟨s, n⟩ ⟨s', n'⟩ ⟨h, h₁, h₂⟩
      simp only at h₁ h₂ ⊢
      have e : g s' = h * g s := (hgu s' (h * g s) (by
        rw [hρm, hg]; exact h₁.symm)).symm
      rw [h₂, e, hlc]
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm |>.trans
        (by rw [mul_comm (lc h) (lc (g s))]))
  have hΨ : ∀ (m : M) q, Ψ (((𝔇.ellFibre φ c).obj b).ρ m q) = m * Ψ q := by
    intro m q
    induction q using Quot.ind with | mk p => exact mul_left_comm _ _ _
  refine ⟨⟨Quot.mk _ (t₀, 1)⟩, fun x y => ?_⟩
  refine ⟨Ψ y * (Ψ x)⁻¹, ?_, fun m hm => ?_⟩
  · induction x using Quot.ind with | mk p =>
    induction y using Quot.ind with | mk p' =>
    show Quot.mk _ (p.1, Ψ (Quot.mk _ p') * (Ψ (Quot.mk _ p))⁻¹ * p.2) = Quot.mk _ p'
    have key : ∀ q : (φ.toFunctor.obj b).V × M,
        (Quot.mk _ q : ((𝔇.ellFibre φ c).obj b).V) = Quot.mk _ (t₀, lc (g q.1) * q.2) :=
      fun q => (Quot.sound ⟨g q.1, (hg q.1).symm, rfl⟩).symm
    refine (key _).trans (Eq.trans ?_ (key p').symm)
    refine congrArg (Quot.mk _) (Prod.ext rfl ?_)
    show lc (g p.1) * (lc (g p'.1) * p'.2 * (lc (g p.1) * p.2)⁻¹ * p.2) = lc (g p'.1) * p'.2
    rw [mul_inv_rev, mul_assoc _ (p.2⁻¹ * _), mul_assoc p.2⁻¹, inv_mul_cancel_comm_assoc,
      mul_comm (_ * p'.2), mul_inv_cancel_left]
  · have := congrArg Ψ hm
    rw [hΨ] at this
    exact eq_mul_inv_of_mul_eq this

/-- The character `χ = id : Π → μ∞` on `S = {s}`, an automorphism of `c = 1` in
`P(K_S•)`. -/
def chiId (P : Type) [CommGroup P] :
    dObj (unitDatum P P).coboundary () ⟶ dObj (unitDatum P P).coboundary () :=
  ⟨fun _ => MonoidHom.id P, rfl⟩

/-- The residue map with constant value `c₀`. -/
def constResidue (P M : Type) [CommGroup P] [CommGroup M] (c₀ : P) :
    unitTorsor.Residue (unitDatum P M).res where
  toFun _ _ _ := c₀
  map_smul _ _ _ := (one_mul _).symm
  map_hom _ _ := rfl

/-- `ℓ(χ)` acts on `ℓ_{E,F}` by `(c(F), χ)`: `[φ, 1] ↦ [φ, ofAdd 1]` for `c(F) = ofAdd 1 ∈ μ₃`.
Catches `ℓ` constant on `P(K_S•)` (identity on morphisms).
Catalogue: rt-con-picard-functor-tors-∞tors-attached-central-extension-g. -/
theorem picardFunctor_map_chi :
    ((((unitDatum μ₃ μ₃).picardFunctor unitTorsor
      (constResidue μ₃ μ₃ (Multiplicative.ofAdd 1))).map (chiId μ₃)).app ⟨()⟩).hom
        (Quot.mk _ ((), 1)) = Quot.mk _ ((), Multiplicative.ofAdd 1) :=
  congrArg (Quot.mk _) (Prod.ext rfl (by simp [chiId, constResidue]))

/-- `ℓ(χ)` acts trivially on `ℓ_{E,F}` when `c(F) = 1` (`F` lifts to `G̃`). Catches `ℓ(χ)` acting
by a constant independent of `Res_{S,F}`.
Catalogue: rt-con-picard-functor-tors-∞tors-attached-central-extension-g. -/
theorem picardFunctor_map_chi_of_lift :
    ((((unitDatum μ₃ μ₃).picardFunctor unitTorsor (constResidue μ₃ μ₃ 1)).map (chiId μ₃)).app
      ⟨()⟩).hom (Quot.mk _ ((), 1)) = Quot.mk _ ((), 1) :=
  congrArg (Quot.mk _) (Prod.ext rfl (by simp [chiId, constResidue]))

/-- Every constant character `ψ ∈ Π∨ = H⁰(X, Π∨)` is an automorphism of every object `c` of
`P(K_S•)`, for any datum: `Π∨ ⊆ Aut(c)`, as in `Π∨tors(X)`.
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing.
Catalogue: rt-con-picard-functor-tors-∞tors-attached-central-extension-g. -/
theorem const_isAut {S P M H Hc : Type} [Fintype S] [Nonempty S] [CommGroup P] [CommGroup M]
    [CommGroup H] [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc) (ψ : P →* M)
    (c : DelignePicardCategory 𝔇.coboundary) :
    ∃ f : c ⟶ c, (f : {κ // 𝔇.coboundary κ * c.as = c.as}).1 = fun _ => ψ :=
  ⟨⟨fun _ => ψ, by rw [𝔇.coboundary_const, one_mul]⟩, rfl⟩

/-- BD §4.1.6, for any datum, `H`-torsor and residue map: a morphism `f` of `P(K_S•)` given by a
constant `ψ ∈ Π∨` acts on `ℓ_E(F)` by `ψ(c(F))`, `[φ, m] ↦ [φ, ψ(c(F)) m]`. Catches `ℓ(χ)` not
through `∏_s χ_s(Res_{s,F} φ)`, or the class `c(F)` inverted.
Catalogue: rt-con-pairing-torsor-s-e-f-associated-torsor-e-pairing.
Catalogue: rt-con-picard-functor-tors-∞tors-attached-central-extension-g. -/
theorem picardFunctor_map_const {S P M H Hc : Type} [Fintype S] [Nonempty S] [CommGroup P]
    [CommGroup M] [CommGroup H] [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc)
    {B : Type} [Category B] (φ : GroupoidTorsor B H) (r : φ.Residue 𝔇.res)
    {x y : DelignePicardCategory 𝔇.coboundary} (f : x ⟶ y) (ψ : P →* M)
    (hf : (f : {κ // 𝔇.coboundary κ * x.as = y.as}).1 = fun _ => ψ) (b : B)
    (p : (φ.toFunctor.obj b).V × M) :
    (((𝔇.picardFunctor φ r).map f).app b).hom (Quot.mk _ p) =
      Quot.mk _ (p.1, ψ (r.liftingClass 𝔇.prod_res b) * p.2) := by
  refine congrArg (Quot.mk _) (Prod.ext rfl ?_)
  show (∏ s, (f : {κ // 𝔇.coboundary κ * x.as = y.as}).1 s (r.toFun b p.1 s)) * p.2 = _
  rw [hf, liftingClass_eq_prod φ r 𝔇.prod_res b p.1, map_prod]

/-- `Res_{S,F} = Res_S` on the regular `μ₃`-torsor, for the datum at `ℙ¹`. -/
def p1RegResidue : regTorsor.Residue p1Datum.res where
  toFun _ x := p1Datum.res x
  map_smul _ h x := map_mul p1Datum.res h x
  map_hom _ _ := rfl

/-- The datum of §4.1 for `X = ℙ¹`, `S = {0, ∞}`, `Π = μ∞ = H = P`: `Res_S h = (h, h⁻¹)`,
`δχ = χ₀ / χ_∞`, `(h, ψ)_P = ψ(h)⁻¹` (as `p1Datum`, for any commutative `P`). -/
def p1DatumGen (P : Type) [CommGroup P] : PoincareResidueDatum (Fin 2) P P P (P →* P) where
  res :=
    { toFun h := ![h, h⁻¹]
      map_one' := by ext i; fin_cases i <;> simp
      map_mul' a b := by ext i; fin_cases i <;> simp [mul_comm] }
  coboundary :=
    { toFun χ := χ 0 * (χ 1)⁻¹
      map_one' := by simp
      map_mul' a b := by simp only [Pi.mul_apply, mul_inv]; exact mul_mul_mul_comm _ _ _ _ }
  poincare :=
    { toFun h :=
        { toFun ψ := (ψ h)⁻¹
          map_one' := by simp
          map_mul' a b := mul_inv (a h) (b h) }
      map_one' := by ext ψ; simp
      map_mul' a b := by
        ext ψ
        show (ψ (a * b))⁻¹ = (ψ a)⁻¹ * (ψ b)⁻¹
        rw [map_mul, mul_inv] }
  poincare_coboundary h χ := by simp [Fin.prod_univ_two]
  prod_res h := by simp [Fin.prod_univ_two]
  exists_res π hπ := by
    rw [Fin.prod_univ_two] at hπ
    refine ⟨π 0, funext fun i => ?_⟩
    fin_cases i
    · rfl
    · exact (eq_inv_of_mul_eq_one_right hπ).symm
  coboundary_const ψ := mul_inv_cancel ψ

/-- The regular `P`-torsor over the one-object groupoid. -/
def regTorsorGen (P : Type) [Group P] : GroupoidTorsor (Discrete Unit) P where
  toFunctor := (Functor.const _).obj (Action.ofMulAction P P)
  isTorsor _ := isTorsor_regular P

/-- `Res_{S,F} = Res_S` on the regular torsor, for `p1DatumGen`. -/
def p1RegResidueGen (P : Type) [CommGroup P] : (regTorsorGen P).Residue (p1DatumGen P).res where
  toFun _ x := (p1DatumGen P).res x
  map_smul _ h x := map_mul (p1DatumGen P).res h x
  map_hom _ _ := rfl

end PicardFunctorSanity
