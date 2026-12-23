/-
A twisted variant of the connected bicategory of integers: the naturality cells of the
associator and of the unitors, the unit of the associator and the naturality cells of a
transformation have non-zero values, so that each of them is visible in a pasted 2-cell.
-/
import Canon.Lemmas.Bicategory.ConnectedIntegerData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The connected bicategory of integers with twisted structure cells

In the model of `Canon.Lemmas.Bicategory.ConnectedIntegerModel` all structure cells have value
`0`. Here the same bicategory and the same tensor product get an associator and unitors whose
components have arbitrary degrees and whose naturality cells have arbitrary values, linear in
the degrees of the 1-cells, and the unit of the associator has an arbitrary value. These are
data of `TensorAssociator` and `TensorUnit`, over which monoidal homomorphism data and monoidal
transformation data are defined; no pentagonator and no 2-unitors are constructed for them.

Homomorphism data on the identity and transformation data between them are given with
components of arbitrary degree, and the two sides of the axioms (MBTA1)–(MBTA3) are computed:
each naturality cell, unit or counit that the pastings contain contributes its own term, with
its sign.

* `ConnectedIntegerModel.Twist`: the nine integers of a twist.
* `ConnectedIntegerModel.kSt`, `ConnectedIntegerModel.kUt`: the twisted associator and unit.
* `ConnectedIntegerModel.kHomX T x w g d`: homomorphism data on the identity with a comparison
  `χ` of degree `x` and the constant cells `ω = w`, `γ = g`, `δ = d`.
* `ConnectedIntegerModel.kTransX`: transformation data `kHomX T x₁ … ⇒ kHomX T x₂ …` with
  components of degree `x₁ - x₂`, naturality cells of value `s deg f`, `Π = q`, `M = e`.
* `ConnectedIntegerModel.mbta1a_twisted`, …, `ConnectedIntegerModel.mbta3b_twisted`: the values
  of the six pasted cells; `ConnectedIntegerModel.mbta1_twisted_iff`,
  `ConnectedIntegerModel.mbta2_twisted_iff`, `ConnectedIntegerModel.mbta3_twisted_iff`: the
  axioms as equations between the parameters.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ConnectedIntegerModel

/-- Strong transformations into the model with components of degree `x` and naturality cells of
value `φ f`, for a function `φ` of 1-cells that is constant along 2-cells and additive. -/
def kTransTw {B : Type*} [Bicategory B] (F G : B ⥤ᵖ KObj) (x : ℤ) (φ : ∀ {a b : B}, (a ⟶ b) → ℤ)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom)
    (φ₂ : ∀ {a b : B} {f g : a ⟶ b} (_ : f ⟶ g), φ f = φ g)
    (φid : ∀ a : B, φ (𝟙 a) = 0)
    (φcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), φ (f ≫ g) = φ f + φ g) :
    F ⟶ G where
  app _ := KCell₁.mk x
  naturality f :=
    isoOfInt (show deg (F.map f) + x = x + deg (G.map f) by rw [hk f, add_comm]) (φ f)
  naturality_naturality {a b f g} η := by
    apply hom₂_ext
    show val (F.map₂ η) + φ g = φ f + val (G.map₂ η)
    rw [hv η, φ₂ η, add_comm]
  naturality_id a := by
    apply hom₂_ext
    show φ (𝟙 a) + val (G.mapId a).hom = val (F.mapId a).hom + (0 + 0)
    rw [φid, hid]
    omega
  naturality_comp f g := by
    apply hom₂_ext
    show φ (f ≫ g) + val (G.mapComp f g).hom
      = val (F.mapComp f g).hom + (0 + (φ g + (0 + (φ f + 0))))
    rw [φcomp, hcomp]
    omega

/-- Invertible modifications into the model with components of value `u`, between strong
transformations with components of equal degree and naturality cells of equal value. -/
def kModIsoTw {B : Type*} [Bicategory B] {F G : B ⥤ᵖ KObj} (η θ : F ⟶ G) (u : ℤ)
    (hk : ∀ x, deg (η.app x) = deg (θ.app x))
    (hv : ∀ {a b : B} (f : a ⟶ b), val (η.naturality f).hom = val (θ.naturality f).hom) :
    η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun x => isoOfInt (hk x) u) (fun f => by
    apply hom₂_ext
    show u + val (θ.naturality f).hom = val (η.naturality f).hom + u
    rw [hv f, add_comm])

/-- Equivalences of pseudofunctors into the model with the transformation `kTransTw`: the
inverse has components of degree `-x` and naturality cells of value `-φ f`; the components of
the unit have value `u`. -/
def kEquivTw {B : Type*} [Bicategory B] (F G : B ⥤ᵖ KObj) (x u : ℤ)
    (φ : ∀ {a b : B}, (a ⟶ b) → ℤ)
    (hk : ∀ {a b : B} (f : a ⟶ b), deg (F.map f) = deg (G.map f))
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom)
    (φ₂ : ∀ {a b : B} {f g : a ⟶ b} (_ : f ⟶ g), φ f = φ g)
    (φid : ∀ a : B, φ (𝟙 a) = 0)
    (φcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), φ (f ≫ g) = φ f + φ g) :
    F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := kTransTw F G x φ hk hv hid hcomp φ₂ φid φcomp)
    (g := kTransTw G F (-x) (fun f => -φ f) (fun f => (hk f).symm) (fun η => (hv η).symm)
      (fun x => (hid x).symm) (fun f g => (hcomp f g).symm) (fun η => congrArg Neg.neg (φ₂ η))
      (fun a => by rw [φid]; rfl) (fun f g => by rw [φcomp]; omega))
    (kModIsoTw _ _ u (fun _ => (add_neg_cancel x).symm) (fun f => by
      show (0 : ℤ) = 0 + (φ f + (0 + (-φ f + 0)))
      omega))
    (kModIso _ _ (fun _ => neg_add_cancel x) (fun f => by
      show 0 + (-φ f + (0 + (φ f + 0))) = (0 : ℤ)
      omega))

/-- The integers of a twist of the model: the coefficients `c₁`, `c₂`, `c₃` of the naturality
cells of the associator, the degree `a` of its components and the value `u` of its unit; the
coefficients `cl`, `cr` of the naturality cells of the unitors and the degrees `dl`, `dr` of
their components. -/
structure Twist where
  /-- The naturality cell of the associator at `(f, g, h)` has value
  `c₁ deg f + c₂ deg g + c₃ deg h`. -/
  c₁ : ℤ
  /-- The coefficient of `deg g`. -/
  c₂ : ℤ
  /-- The coefficient of `deg h`. -/
  c₃ : ℤ
  /-- The degree of the components of the associator. -/
  a : ℤ
  /-- The value of the components of the unit `1 ≅ a ≫ a•` of the associator. -/
  u : ℤ
  /-- The naturality cell of the left unitor at `f` has value `cl deg f`. -/
  cl : ℤ
  /-- The degree of the components of the left unitor. -/
  dl : ℤ
  /-- The naturality cell of the right unitor at `f` has value `cr deg f`. -/
  cr : ℤ
  /-- The degree of the components of the right unitor. -/
  dr : ℤ

/-- The tensor product of the model with the associator twisted by `T`. -/
def kSt (T : Twist) : TensorAssociator KObj :=
  ⟨kTensor, kEquivTw _ _ T.a T.u
    (fun f => T.c₁ * deg f.1.1 + T.c₂ * deg f.1.2 + T.c₃ * deg f.2)
    (fun _ => add_assoc _ _ _) (fun _ => add_assoc _ _ _) (fun _ => rfl) (fun _ _ => rfl)
    (fun η => by
      have h₁ : deg _ = deg _ := KCell₂.eq η.1.1
      have h₂ : deg _ = deg _ := KCell₂.eq η.1.2
      have h₃ : deg _ = deg _ := KCell₂.eq η.2
      rw [h₁, h₂, h₃])
    (fun _ => by
      show T.c₁ * 0 + T.c₂ * 0 + T.c₃ * 0 = 0
      simp)
    (fun f g => by
      show T.c₁ * (deg f.1.1 + deg g.1.1) + T.c₂ * (deg f.1.2 + deg g.1.2) +
        T.c₃ * (deg f.2 + deg g.2) = _
      ring)⟩

/-- The unit `0` of the model with the unitors twisted by `T`. -/
def kUt (T : Twist) : TensorUnit (kSt T) :=
  ⟨⟨0⟩,
    kEquivTw _ _ T.dl 0 (fun f => T.cl * deg f) (fun _ => zero_add _) (fun _ => zero_add _)
      (fun _ => rfl) (fun _ _ => rfl)
      (fun η => by have h : deg _ = deg _ := KCell₂.eq η; rw [h])
      (fun _ => mul_zero T.cl) (fun f g => mul_add T.cl (deg f) (deg g)),
    kEquivTw _ _ T.dr 0 (fun f => T.cr * deg f) (fun _ => add_zero _) (fun _ => add_zero _)
      (fun _ => rfl) (fun _ _ => rfl)
      (fun η => by have h : deg _ = deg _ := KCell₂.eq η; rw [h])
      (fun _ => mul_zero T.cr) (fun f g => mul_add T.cr (deg f) (deg g))⟩

/-- The naturality cells of the twisted associator. -/
theorem val_assocNat_tw (T : Twist) {X Y Z X' Y' Z' : KObj} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    val ((kSt T).assocNat f g h).hom = T.c₁ * deg f + T.c₂ * deg g + T.c₃ * deg h := rfl

/-- The naturality cells of the twisted left unitor. -/
theorem val_lNat_tw (T : Twist) {X X' : KObj} (f : X ⟶ X') :
    val ((kUt T).lNat f).hom = T.cl * deg f := rfl

/-- The naturality cells of the twisted right unitor. -/
theorem val_rNat_tw (T : Twist) {X X' : KObj} (f : X ⟶ X') :
    val ((kUt T).rNat f).hom = T.cr * deg f := rfl

/-- Value rule: the pasting of two naturality squares has the sum of their values. -/
theorem val_pasteNat {a b c a' b' c' : KObj} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
    (n₂ : v ≫ x₂' ≅ x₂ ≫ w) : val (pasteNat n₁ n₂).hom = val n₁.hom + val n₂.hom := by
  show 0 + (val n₁.hom + (0 + (val n₂.hom + 0))) = _
  omega

/-- Value rule: the tensor of two naturality squares has the sum of their values. -/
theorem val_tensorNat_tw (T : Twist) {a b a' b' c d c' d' : KObj} {u : a ⟶ a'} {u' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    val ((kSt T).tensorNat σ τ).hom = val σ.hom + val τ.hom := by
  show 0 + ((val σ.hom + val τ.hom) + 0) = _
  omega

/-- Value rule: the identity homomorphism keeps the value of a naturality square. -/
theorem val_mapSquare_id {a b c d : KObj} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    (n : p ≫ x' ≅ x ≫ q) : val ((Pseudofunctor.id KObj).mapSquare n).hom = val n.hom := by
  show 0 + (val n.hom + 0) = _
  omega

/-- Value rule: a vertical composite has the sum of the values. -/
theorem val_comp_eq {a b : KObj} {f g h : a ⟶ b} {x : f ⟶ g} {y : g ⟶ h} {p q : ℤ}
    (hx : val x = p) (hy : val y = q) : val (x ≫ y) = p + q :=
  congrArg₂ (· + ·) hx hy

/-- Value rule: the pasting of naturality squares has the sum of the values. -/
theorem val_pasteNat_eq {a b c a' b' c' : KObj} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} {n₁ : u ≫ x₁' ≅ x₁ ≫ v}
    {n₂ : v ≫ x₂' ≅ x₂ ≫ w} {p q : ℤ} (h₁ : val n₁.hom = p) (h₂ : val n₂.hom = q) :
    val (pasteNat n₁ n₂).hom = p + q :=
  (val_pasteNat n₁ n₂).trans (congrArg₂ (· + ·) h₁ h₂)

/-- Value rule: the tensor of naturality squares has the sum of the values. -/
theorem val_tensorNat_eq (T : Twist) {a b a' b' c d c' d' : KObj} {u : a ⟶ a'} {u' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    {σ : u ≫ x' ≅ x ≫ u'} {τ : v ≫ y' ≅ y ≫ v'} {p q : ℤ} (hσ : val σ.hom = p)
    (hτ : val τ.hom = q) : val ((kSt T).tensorNat σ τ).hom = p + q :=
  (val_tensorNat_tw T σ τ).trans (congrArg₂ (· + ·) hσ hτ)

/-- Value rule: the identity homomorphism keeps the value of a naturality square. -/
theorem val_mapSquare_id_eq {a b c d : KObj} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    {n : p ≫ x' ≅ x ≫ q} {r : ℤ} (h : val n.hom = r) :
    val ((Pseudofunctor.id KObj).mapSquare n).hom = r :=
  (val_mapSquare_id n).trans h

/-- 2-cells of the model whose values are computed to be equal are equal. -/
theorem hom₂_ext_of {a b : KObj} {f g : a ⟶ b} {x y : f ⟶ g} {p q : ℤ} (hx : val x = p)
    (hy : val y = q) (h : p = q) : x = y :=
  hom₂_ext (hx.trans (h.trans hy.symm))

/-- An equivalence between two objects of the model, of degree `k`, with unit and counit of
value `0`. -/
def kObjEquiv (a b : KObj) (k : ℤ) : a ≌ b where
  hom := oneCell a b k
  inv := oneCell b a (-k)
  unit := iso₀ (add_neg_cancel k).symm
  counit := iso₀ (neg_add_cancel k)
  left_triangle := Iso.ext (hom₂_ext rfl)

/-- The comparison `A ⊗ B → A ⊗ B` of degree `x` of the identity homomorphism with the tensor
of the model; its naturality cells have value `0`. -/
def kχx (T : Twist) (x : ℤ) :
    ((Pseudofunctor.id KObj).prod (Pseudofunctor.id KObj)).comp (kSt T).tensor ≌
      (kSt T).tensor.comp (Pseudofunctor.id KObj) :=
  kEquivTw _ _ x 0 (fun _ => 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- The naturality cells of `kχx` have value `0`. -/
theorem val_kχx_naturality (T : Twist) (x : ℤ) {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B') :
    val (tensorComparisonNat (S := kSt T) (S' := kSt T) (kχx T x).hom f g).hom = 0 := rfl

/-- Monoidal homomorphism data on the identity of the twisted model: the comparison `χ` has
degree `x`, the unit comparison degree `-x`, and the cells are constant, `ω = w`, `γ = g`,
`δ = d`. -/
def kHomX (T : Twist) (x w g d : ℤ) : MonoidalHomomorphismData (kUt T) (kUt T) where
  toPseudofunctor := Pseudofunctor.id KObj
  χ := kχx T x
  ι := kObjEquiv _ _ (-x)
  ω _ _ _ := isoOfInt (show (x + 0) + (x + T.a) = T.a + ((0 + x) + x) by omega) w
  ω_naturality f g h := hom₂_ext_of
    (val_comp_eq (val_whiskerLeft_eq _ (val_isoOfInt _ w))
      (val_pasteNat_eq (val_assocNat_tw T f g h)
        (val_pasteNat_eq (val_tensorNat_eq T (val_idNat _) (val_kχx_naturality T x g h))
          (val_kχx_naturality T x _ _))))
    (val_comp_eq (val_pasteNat_eq
        (val_tensorNat_eq T (val_kχx_naturality T x f g) (val_idNat _))
        (val_pasteNat_eq (val_kχx_naturality T x _ _)
          (val_mapSquare_id_eq (val_assocNat_tw T f g h))))
      (val_whiskerRight_eq (val_isoOfInt _ w) _))
    (by ring)
  γ _ := isoOfInt (show T.dl = (-x + 0) + (x + T.dl) by omega) g
  γ_naturality f := hom₂_ext_of
    (val_comp_eq (val_whiskerLeft_eq _ (val_isoOfInt _ g))
      (val_pasteNat_eq (val_tensorNat_eq T (p := 0) rfl (val_idNat _))
        (val_pasteNat_eq (val_kχx_naturality T x _ _)
          (val_mapSquare_id_eq (val_lNat_tw T f)))))
    (val_comp_eq (val_lNat_tw T f) (val_whiskerRight_eq (val_isoOfInt _ g) _))
    (by ring)
  δ _ := isoOfInt (show (0 + -x) + (x + T.dr) = T.dr by omega) d
  δ_naturality f := hom₂_ext_of
    (val_comp_eq (val_whiskerLeft_eq _ (val_isoOfInt _ d)) (val_rNat_tw T f))
    (val_comp_eq (val_pasteNat_eq (val_tensorNat_eq T (q := 0) (val_idNat _) rfl)
        (val_pasteNat_eq (val_kχx_naturality T x _ _)
          (val_mapSquare_id_eq (val_rNat_tw T f))))
      (val_whiskerRight_eq (val_isoOfInt _ d) _))
    (by ring)

/-- Monoidal transformation data `kHomX T x₁ w₁ g₁ d₁ ⇒ kHomX T x₂ w₂ g₂ d₂`: the components
have degree `x₁ - x₂`, the naturality cell at `f` has value `s deg f`, and the cells are
constant, `Π = q`, `M = e`. -/
def kTransX (T : Twist) (x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e : ℤ) :
    MonoidalTransformationData (kHomX T x₁ w₁ g₁ d₁) (kHomX T x₂ w₂ g₂ d₂) where
  toStrongTrans := kTransTw _ _ (x₁ - x₂) (fun f => s * deg f) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun η => by have h : deg _ = deg _ := KCell₂.eq η; rw [h])
    (fun _ => mul_zero s) (fun f g => mul_add s (deg f) (deg g))
  tensorMod _ _ := isoOfInt (show ((x₁ - x₂) + (x₁ - x₂)) + x₂ = x₁ + (x₁ - x₂) by omega) q
  tensorMod_naturality f g := hom₂_ext_of
    (val_comp_eq (val_whiskerLeft_eq _ (val_isoOfInt _ q))
      (val_pasteNat_eq (val_kχx_naturality T x₁ f g)
        (show val _ = s * (deg f + deg g) from rfl)))
    (val_comp_eq (val_pasteNat_eq (val_tensorNat_eq T
          (show val _ = s * deg f from rfl) (show val _ = s * deg g from rfl))
        (val_kχx_naturality T x₂ f g))
      (val_whiskerRight_eq (val_isoOfInt _ q) _))
    (by ring)
  unitMod := isoOfInt (show -x₁ + (x₁ - x₂) = -x₂ by omega) e

/-! ### The values of the structure cells -/

section Values

variable (T : Twist)

/-- Value rule: the inverse of an invertible 2-cell has the opposite value. -/
theorem val_symm_eq {a b : KObj} {f g : a ⟶ b} {e : f ≅ g} {p : ℤ} (h : val e.hom = p) :
    val e.symm.hom = -p :=
  (val_inv e).trans (congrArg Neg.neg h)

/-- Value rule: whiskering on the left keeps the value. -/
theorem val_whiskerLeftIso_eq {a b c : KObj} {f : a ⟶ b} {g h : b ⟶ c} {e : g ≅ h} {p : ℤ}
    (he : val e.hom = p) : val (whiskerLeftIso f e).hom = p := he

/-- Value rule: whiskering on the right keeps the value. -/
theorem val_whiskerRightIso_eq {a b c : KObj} {f g : a ⟶ b} {e : f ≅ g} {p : ℤ}
    (he : val e.hom = p) {h : b ⟶ c} : val (whiskerRightIso e h).hom = p := he

/-- Value rule: a composite of invertible 2-cells has the sum of the values. -/
theorem val_trans_eq {a b : KObj} {f g h : a ⟶ b} {e₁ : f ≅ g} {e₂ : g ≅ h} {p q : ℤ}
    (h₁ : val e₁.hom = p) (h₂ : val e₂.hom = q) : val (e₁ ≪≫ e₂).hom = p + q :=
  congrArg₂ (· + ·) h₁ h₂

/-- Value rule: the tensor of two invertible 2-cells has the sum of the values. -/
theorem val_tensorHomIso_eq {X X' Y Y' : KObj} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    {e₁ : f ≅ f'} {e₂ : g ≅ g'} {p q : ℤ} (h₁ : val e₁.hom = p) (h₂ : val e₂.hom = q) :
    val ((kSt T).tensorHomIso e₁ e₂).hom = p + q :=
  congrArg₂ (· + ·) h₁ h₂

/-- Value rule: the tensor of two pentagon-shaped invertible 2-cells has the sum of the
values. -/
theorem val_tensorIso3_eq {a b c d b' a' e f g e' : KObj} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
    {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e} {z₂ : e ⟶ f} {z₃ : f ⟶ g}
    {w₁ : a' ⟶ e'} {w₂ : e' ⟶ g} {π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂}
    {p q : ℤ} (h₁ : val π₁.hom = p) (h₂ : val π₂.hom = q) :
    val ((kSt T).tensorIso3 π₁ π₂).hom = p + q := by
  show 0 + (0 + ((val π₁.hom + val π₂.hom) + 0)) = _
  rw [h₁, h₂]
  omega

/-- The components of the unit of the twisted associator have value `u`. -/
theorem val_assocUnitIso_tw (X Y Z : KObj) : val ((kSt T).assocUnitIso X Y Z).hom = T.u := rfl

/-- The components of the counit of the twisted associator have value `-u`. -/
theorem val_assocCounitIso_tw (X Y Z : KObj) :
    val ((kSt T).assocCounitIso X Y Z).hom = -T.u := by
  show (0 + ((0 + (0 + -T.u)) + 0)) + 0 = -T.u
  omega

variable (x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e : ℤ)

/-- The cell `ω` of `kHomX` has value `w`. -/
theorem val_kHomX_ω (A B C : KObj) : val ((kHomX T x₁ w₁ g₁ d₁).ω A B C).hom = w₁ := rfl

/-- The cell `γ` of `kHomX` has value `g`. -/
theorem val_kHomX_γ (A : KObj) : val ((kHomX T x₁ w₁ g₁ d₁).γ A).hom = g₁ := rfl

/-- The cell `δ` of `kHomX` has value `d`. -/
theorem val_kHomX_δ (A : KObj) : val ((kHomX T x₁ w₁ g₁ d₁).δ A).hom = d₁ := rfl

/-- The cell `M` of `kTransX` has value `e`. -/
theorem val_kTransX_unitMod :
    val (kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).unitMod.hom = e := rfl

/-- The split `Π` of `kTransX` has the value `q` of `Π`. -/
theorem val_kTransX_splitTensorMod (A B : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).splitTensorMod A B).hom = q := by
  show 0 + ((0 + (0 + 0)) + q) = q
  omega

/-- The naturality cell of the twisted associator at `(θ_A, 1, 1)`. -/
theorem val_assocNat_kTransX₁ (A Y Z : KObj) :
    val ((kSt T).assocNat ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).app A) (𝟙 Y) (𝟙 Z)).hom =
      T.c₁ * (x₁ - x₂) := by
  show T.c₁ * (x₁ - x₂) + T.c₂ * 0 + T.c₃ * 0 = _
  ring

/-- The naturality cell of the twisted associator at `(1, θ_B, 1)`. -/
theorem val_assocNat_kTransX₂ (X B Z : KObj) :
    val ((kSt T).assocNat (𝟙 X) ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).app B) (𝟙 Z)).hom =
      T.c₂ * (x₁ - x₂) := by
  show T.c₁ * 0 + T.c₂ * (x₁ - x₂) + T.c₃ * 0 = _
  ring

/-- The naturality cell of the twisted associator at `(1, 1, θ_C)`. -/
theorem val_assocNat_kTransX₃ (X Y C : KObj) :
    val ((kSt T).assocNat (𝟙 X) (𝟙 Y) ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).app C)).hom =
      T.c₃ * (x₁ - x₂) := by
  show T.c₁ * 0 + T.c₂ * 0 + T.c₃ * (x₁ - x₂) = _
  ring

/-- The naturality cell of the twisted left unitor at `θ_A`. -/
theorem val_lNat_kTransX (A : KObj) :
    val ((kUt T).lNat ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).app A)).hom =
      T.cl * (x₁ - x₂) := rfl

/-- The naturality cell of the twisted right unitor at `θ_A`. -/
theorem val_rNat_kTransX (A : KObj) :
    val ((kUt T).rNat ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).app A)).hom =
      T.cr * (x₁ - x₂) := rfl

/-- The naturality cell of `kTransX` at a component of the associator. -/
theorem val_kTransX_naturality_assocApp (A B C : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).naturality ((kSt T).assocApp A B C)).hom =
      s * T.a := rfl

/-- The naturality cell of `kTransX` at a component of the left unitor. -/
theorem val_kTransX_naturality_lApp (A : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).naturality ((kUt T).lApp A)).hom =
      s * T.dl := rfl

/-- The naturality cell of `kTransX` at a component of the right unitor. -/
theorem val_kTransX_naturality_rApp (A : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).naturality ((kUt T).rApp A)).hom =
      s * T.dr := rfl

/-- The side (MBTA1.a) in the twisted model: the cell `ω` of the source, twice `Π`, the
naturality cell of the associator at `(1, 1, θ_C)` inverted, the naturality cell of `θ` at the
associator inverted, and the unit of the associator inverted. -/
theorem mbta1a_twisted (A B C : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta1a A B C).hom =
      w₁ + 2 * q - T.c₃ * (x₁ - x₂) - s * T.a - T.u :=
  Eq.trans
    (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq (val_whiskerRightIso_eq
        (val_symm_eq (val_assocNat_kTransX₃ T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e _ _ C)))))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq
        (val_whiskerRightIso_eq (val_symm_eq (val_assocUnitIso_tw T _ _ _))))))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerRightIso_eq (val_tensorIso3_eq T (val_kTransX_splitTensorMod T x₁ w₁
        g₁ d₁ x₂ w₂ g₂ d₂ s q e A B) (by rfl : val _ = (0 : ℤ))))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerRightIso_eq (val_kTransX_splitTensorMod T x₁
        w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e _ C)))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq (val_symm_eq
        (val_kTransX_naturality_assocApp T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A B C))))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerRightIso_eq (val_kHomX_ω T x₁ w₁ g₁ d₁ A B C))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (by rfl : val _ = (0 : ℤ))))))))))))))))))))))))
    (by ring)

/-- The side (MBTA1.b) in the twisted model: the cell `ω` of the target, twice `Π`, the
naturality cells of the associator at `(1, θ_B, 1)` and at `(θ_A, 1, 1)`, and the counit of the
associator. -/
theorem mbta1b_twisted (A B C : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta1b A B C).hom =
      w₂ + 2 * q + (T.c₁ + T.c₂) * (x₁ - x₂) - T.u :=
  Eq.trans
    (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq
      (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq (val_kHomX_ω T x₂ w₂ g₂ d₂ A B C))))))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq
        (val_whiskerLeftIso_eq (val_whiskerRightIso_eq (val_assocCounitIso_tw T _ _ _))))))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerRightIso_eq (val_assocNat_kTransX₂ T x₁ w₁ g₁
        d₁ x₂ w₂ g₂ d₂ s q e _ B _)))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq (val_whiskerRightIso_eq
        (val_tensorIso3_eq T (by rfl : val _ = (0 : ℤ)) (val_kTransX_splitTensorMod T x₁ w₁ g₁ d₁ x₂
        w₂ g₂ d₂ s q e B C)))))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerRightIso_eq (val_assocNat_kTransX₁ T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A
        _ _))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq (val_kTransX_splitTensorMod T x₁ w₁ g₁ d₁ x₂ w₂
        g₂ d₂ s q e A _))))))))))))))))))))
    (by ring)

/-- The side (MBTA2.a) in the twisted model: `Π`, the naturality cell of `θ` at the left unitor
inverted, the cell `γ` of the source inverted, and the naturality cell of the left unitor at
`θ_A` inverted. -/
theorem mbta2a_twisted (A : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta2a A).hom =
      q - s * T.dl - g₁ - T.cl * (x₁ - x₂) :=
  Eq.trans
    (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerRightIso_eq (val_kTransX_splitTensorMod T x₁
        w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e _ A)))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq (val_symm_eq
        (val_kTransX_naturality_lApp T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A))))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerRightIso_eq (val_symm_eq (val_kHomX_γ T x₁ w₁ g₁ d₁ A)))
      (val_symm_eq (val_lNat_kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A))))))))))
    (by ring)

/-- The side (MBTA2.b) in the twisted model: the cell `M` and the cell `γ` of the target
inverted. -/
theorem mbta2b_twisted (A : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta2b A).hom = e - g₂ :=
  Eq.trans
    (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerRightIso_eq (val_trans_eq (by rfl : val _ = (0 : ℤ))
        (val_tensorHomIso_eq T (val_kTransX_unitMod T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e) (by rfl : val _ =
        (0 : ℤ)))))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_whiskerLeftIso_eq (val_symm_eq (val_kHomX_γ T x₂ w₂ g₂ d₂ A))))))))
    (by ring)

/-- The side `mbta3a` in the twisted model: `Π`, the naturality cell of `θ` at the right unitor
inverted, the cell `δ` of the source, and the naturality cell of the right unitor at `θ_A`
inverted. -/
theorem mbta3a_twisted (A : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta3a A).hom =
      q - s * T.dr + d₁ - T.cr * (x₁ - x₂) :=
  Eq.trans
    (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerRightIso_eq (val_kTransX_splitTensorMod T x₁
        w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A _)))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerLeftIso_eq (val_symm_eq
        (val_kTransX_naturality_rApp T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A))))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerRightIso_eq (val_kHomX_δ T x₁ w₁ g₁ d₁ A))
      (val_symm_eq (val_rNat_kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A)))))))))))))
    (by ring)

/-- The side `mbta3b` in the twisted model: the cell `M` and the cell `δ` of the target. -/
theorem mbta3b_twisted (A : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta3b A).hom = e + d₂ :=
  Eq.trans
    (val_trans_eq (by rfl : val _ = (0 : ℤ))
      (val_trans_eq (val_whiskerLeftIso_eq (val_whiskerRightIso_eq (val_trans_eq (by rfl : val _ =
        (0 : ℤ)) (val_tensorHomIso_eq T (by rfl : val _ = (0 : ℤ)) (val_kTransX_unitMod T x₁ w₁ g₁ d₁
        x₂ w₂ g₂ d₂ s q e)))))
      (val_whiskerLeftIso_eq (val_kHomX_δ T x₂ w₂ g₂ d₂ A))))
    (by ring)

/-- (MBTA1) in the twisted model: the cells `ω` of source and target differ by the three
naturality cells of the associator at `θ` and the naturality cell of `θ` at the associator. -/
theorem mbta1_twisted_iff :
    (kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).MBTA1 ↔
      w₁ - w₂ = (T.c₁ + T.c₂ + T.c₃) * (x₁ - x₂) + s * T.a := by
  have ha := mbta1a_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e
  have hb := mbta1b_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e
  constructor
  · intro h
    have h' : val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta1a ⟨0⟩ ⟨0⟩ ⟨0⟩).hom =
        val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta1b ⟨0⟩ ⟨0⟩ ⟨0⟩).hom :=
      congrArg val (h ⟨0⟩ ⟨0⟩ ⟨0⟩)
    rw [ha, hb] at h'
    linear_combination h'
  · intro h A B C
    change ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta1a A B C).hom =
      ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta1b A B C).hom
    apply hom₂_ext
    rw [ha, hb]
    linear_combination h

/-- (MBTA2) in the twisted model. -/
theorem mbta2_twisted_iff :
    (kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).MBTA2 ↔
      q - s * T.dl - g₁ - T.cl * (x₁ - x₂) = e - g₂ := by
  have ha := mbta2a_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e
  have hb := mbta2b_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e
  constructor
  · intro h
    have h' : val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta2a ⟨0⟩).hom =
        val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta2b ⟨0⟩).hom :=
      congrArg val (h ⟨0⟩)
    rwa [ha, hb] at h'
  · intro h A
    change ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta2a A).hom =
      ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta2b A).hom
    apply hom₂_ext
    rw [ha, hb]
    exact h

/-- (MBTA3) in the twisted model. -/
theorem mbta3_twisted_iff :
    (kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).MBTA3 ↔
      q - s * T.dr + d₁ - T.cr * (x₁ - x₂) = e + d₂ := by
  have ha := mbta3a_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e
  have hb := mbta3b_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e
  constructor
  · intro h
    have h' : val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta3a ⟨0⟩).hom =
        val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta3b ⟨0⟩).hom :=
      congrArg val (h ⟨0⟩)
    rwa [ha, hb] at h'
  · intro h A
    change ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta3a A).hom =
      ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta3b A).hom
    apply hom₂_ext
    rw [ha, hb]
    exact h

end Values

end CategoryTheory.Bicategory.ConnectedIntegerModel
