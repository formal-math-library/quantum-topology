import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Pi.Monoidal

/-!
# Sheaves on sets

A sheaf on a set `X` with values in a category `V` is a family of objects of `V` indexed by `X`.
For a map of sets `f : X → Y` the inverse image `f^*` is the reindexing of families and the direct
image with compact supports `f_!` is the coproduct over the fibres, `(f_! K)_y = ∐_{f x = y} K_x`.
-/

open CategoryTheory Limits MonoidalCategory

universe w v u

noncomputable section

namespace ComplementaryLemmas.SetSheaves

variable {V : Type u} [Category.{v} V]

/-- The inverse image `f^*` of families along a map of sets: `(f^* K)_x = K_(f x)`. -/
abbrev pull {X Y : Type w} (f : X → Y) : (Y → V) ⥤ (X → V) :=
  Functor.pi' fun x ↦ Pi.eval (fun _ : Y ↦ V) (f x)

variable [HasCoproducts.{w} V]

/-- The direct image with compact supports of families: `(f_! K)_y` is the coproduct of the `K_x`
over the points `x` of the fibre of `y`. -/
def push {X Y : Type w} (f : X → Y) : (X → V) ⥤ (Y → V) where
  obj K y := ∐ fun x : {x // f x = y} ↦ K x
  map φ y := Limits.Sigma.map fun x : {x // f x = y} ↦ φ x
  map_id K := by
    funext y
    exact Limits.Sigma.hom_ext _ _ fun x ↦ by simp [Pi.id_apply]
  map_comp φ ψ := by
    funext y
    exact Limits.Sigma.hom_ext _ _ fun x ↦ by simp [Pi.comp_apply]

/-- The inclusion of `K_x` in the stalk of `f_! K` at `f x`. -/
def inc {X Y : Type w} (f : X → Y) (K : X → V) (x : X) : K x ⟶ (push f).obj K (f x) :=
  Limits.Sigma.ι (fun x' : {x' // f x' = f x} ↦ K x') ⟨x, rfl⟩

/-- Two maps out of `f_! K` are equal if they are equal on every `K_x`. -/
theorem push_hom_ext {X Y : Type w} {f : X → Y} {K : X → V} {L : Y → V}
    {φ ψ : (push f).obj K ⟶ L} (h : ∀ x, inc f K x ≫ φ (f x) = inc f K x ≫ ψ (f x)) : φ = ψ := by
  funext y
  refine Limits.Sigma.hom_ext _ _ fun x ↦ ?_
  obtain ⟨x, rfl⟩ := x
  exact h x

/-- The map out of `f_! K` given by its values on the `K_x`. -/
def desc {X Y : Type w} (f : X → Y) {K : X → V} {L : Y → V} (ψ : ∀ x, K x ⟶ L (f x)) :
    (push f).obj K ⟶ L := fun y ↦
  Limits.Sigma.desc fun x : {x // f x = y} ↦ ψ x ≫ eqToHom (congrArg L x.2)

@[reassoc (attr := simp)]
theorem inc_desc {X Y : Type w} (f : X → Y) {K : X → V} {L : Y → V} (ψ : ∀ x, K x ⟶ L (f x))
    (x : X) : inc f K x ≫ desc f ψ (f x) = ψ x :=
  (Limits.Sigma.ι_desc _ _).trans (Category.comp_id _)

@[reassoc (attr := simp)]
theorem inc_map {X Y : Type w} (f : X → Y) {K K' : X → V} (φ : K ⟶ K') (x : X) :
    inc f K x ≫ (push f).map φ (f x) = φ x ≫ inc f K' x :=
  Limits.Sigma.ι_map (fun x' : {x' // f x' = f x} ↦ φ x') ⟨x, rfl⟩

/-- `𝟙_! ≅ 𝟭`: the fibre of the identity over a point is that point. -/
def pushId (X : Type w) : push (V := V) (id : X → X) ≅ 𝟭 (X → V) :=
  NatIso.ofComponents (fun K ↦
    { hom := desc id fun x ↦ 𝟙 (K x)
      inv := fun x ↦ inc id K x
      hom_inv_id := push_hom_ext fun x ↦ by
        refine (inc_desc_assoc id (L := K) (fun x ↦ 𝟙 (K x)) x _).trans ?_
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      inv_hom_id := funext fun x ↦ inc_desc id (L := K) (fun x ↦ 𝟙 (K x)) x })
    fun {K K'} φ ↦ push_hom_ext fun x ↦ by
      refine (inc_map_assoc id φ x _).trans ?_
      refine (congrArg (φ x ≫ ·) (inc_desc id (L := K') (fun x ↦ 𝟙 (K' x)) x)).trans ?_
      refine Eq.trans ?_ (inc_desc_assoc id (L := K) (fun x ↦ 𝟙 (K x)) x _).symm
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison `(g ∘ f)_! K → g_! f_! K`: a point of the fibre of `g ∘ f` over `z` is a point
`y` of the fibre of `g` and a point of the fibre of `f` over `y`. -/
def pushCompHom {X Y Z : Type w} (f : X → Y) (g : Y → Z) (K : X → V) :
    (push (g ∘ f)).obj K ⟶ (push g).obj ((push f).obj K) :=
  desc (g ∘ f) fun x ↦ inc f K x ≫ inc g ((push f).obj K) (f x)

@[reassoc (attr := simp)]
theorem inc_pushCompHom {X Y Z : Type w} (f : X → Y) (g : Y → Z) (K : X → V) (x : X) :
    inc (g ∘ f) K x ≫ pushCompHom f g K (g (f x)) = inc f K x ≫ inc g ((push f).obj K) (f x) :=
  inc_desc (g ∘ f) _ x

/-- The inverse comparison `g_! f_! K → (g ∘ f)_! K`. -/
def pushCompInv {X Y Z : Type w} (f : X → Y) (g : Y → Z) (K : X → V) :
    (push g).obj ((push f).obj K) ⟶ (push (g ∘ f)).obj K :=
  desc g (desc f (L := fun y ↦ (push (g ∘ f)).obj K (g y)) fun x ↦ inc (g ∘ f) K x)

@[reassoc (attr := simp)]
theorem inc_inc_pushCompInv {X Y Z : Type w} (f : X → Y) (g : Y → Z) (K : X → V) (x : X) :
    inc f K x ≫ inc g ((push f).obj K) (f x) ≫ pushCompInv f g K (g (f x)) = inc (g ∘ f) K x :=
  (congrArg (inc f K x ≫ ·) (inc_desc g _ (f x))).trans
    (inc_desc f (L := fun y ↦ (push (g ∘ f)).obj K (g y)) _ x)

/-- Two maps out of `g_! f_! K` are equal if they are equal on every `K_x`. -/
theorem push_push_hom_ext {X Y Z : Type w} {f : X → Y} {g : Y → Z} {K : X → V} {L : Z → V}
    {φ ψ : (push g).obj ((push f).obj K) ⟶ L}
    (h : ∀ x, inc f K x ≫ inc g _ (f x) ≫ φ (g (f x)) = inc f K x ≫ inc g _ (f x) ≫ ψ (g (f x))) :
    φ = ψ :=
  push_hom_ext fun y ↦ congrFun (push_hom_ext (f := f) (K := K) (L := fun y ↦ L (g y))
    (φ := fun y ↦ inc g _ y ≫ φ (g y)) (ψ := fun y ↦ inc g _ y ≫ ψ (g y)) h) y

/-- `(g ∘ f)_! ≅ f_! ⋙ g_!`. -/
def pushComp {X Y Z : Type w} (f : X → Y) (g : Y → Z) :
    push (V := V) (g ∘ f) ≅ push f ⋙ push g :=
  NatIso.ofComponents (fun K ↦
    { hom := pushCompHom f g K
      inv := pushCompInv f g K
      hom_inv_id := push_hom_ext fun x ↦ by
        refine (inc_pushCompHom_assoc f g K x _).trans ?_
        exact (inc_inc_pushCompInv f g K x).trans (Category.comp_id _).symm
      inv_hom_id := push_push_hom_ext fun x ↦ by
        refine (inc_inc_pushCompInv_assoc f g K x _).trans ?_
        refine (inc_pushCompHom f g K x).trans ?_
        exact congrArg (inc f K x ≫ ·) (Category.comp_id _).symm })
    fun {K K'} φ ↦ push_hom_ext fun x ↦ by
      refine (inc_map_assoc (g ∘ f) φ x _).trans ?_
      refine (congrArg (φ x ≫ ·) (inc_pushCompHom f g K' x)).trans ?_
      refine Eq.trans ?_ (inc_pushCompHom_assoc f g K x _).symm
      refine (inc_map_assoc f φ x _).symm.trans (congrArg (inc f K x ≫ ·) ?_)
      exact (inc_map g ((push f).map φ) (f x)).symm

/-- The inclusion of `K_x` in the stalk of `f_! K` at a point `y` equal to `f x`. -/
def incAt {X Y : Type w} (f : X → Y) (K : X → V) (x : X) {y : Y} (h : f x = y) :
    K x ⟶ (push f).obj K y :=
  Limits.Sigma.ι (fun x' : {x' // f x' = y} ↦ K x') ⟨x, h⟩

@[reassoc (attr := simp)]
theorem incAt_map {X Y : Type w} (f : X → Y) {K K' : X → V} (φ : K ⟶ K') (x : X) {y : Y}
    (h : f x = y) : incAt f K x h ≫ (push f).map φ y = φ x ≫ incAt f K' x h := by
  subst h
  exact inc_map f φ x

section BaseChange

variable {X X' Y Y' : Type w} {f : X → Y} {f' : X' → Y'} {g : Y' → Y} {g' : X' → X}

/-- In a fibre square of sets, `g'` maps the fibre of `f'` over `y'` bijectively to the fibre of `f`
over `g y'`. -/
def fibreEquiv (comm : ∀ x', f (g' x') = g (f' x'))
    (cart : ∀ x y', f x = g y' → ∃! x', g' x' = x ∧ f' x' = y') (y' : Y') :
    {x' // f' x' = y'} ≃ {x // f x = g y'} :=
  Equiv.ofBijective (fun x' ↦ ⟨g' x', (comm x').trans (congrArg g x'.2)⟩)
    ⟨fun a b h ↦ Subtype.ext ((cart (g' a) y' ((comm a).trans (congrArg g a.2))).unique
        ⟨rfl, a.2⟩ ⟨(congrArg Subtype.val h).symm, b.2⟩),
      fun x ↦ by
        obtain ⟨x', ⟨h₁, h₂⟩, -⟩ := cart x y' x.2
        exact ⟨⟨x', h₂⟩, Subtype.ext h₁⟩⟩

/-- Base change for a fibre square of sets on a family: `(f'_! g'^* K)_(y') ≅ (f_! K)_(g y')`. -/
def baseChangeIso (comm : ∀ x', f (g' x') = g (f' x'))
    (cart : ∀ x y', f x = g y' → ∃! x', g' x' = x ∧ f' x' = y') (K : X → V) :
    (push f').obj ((pull g').obj K) ≅ (pull g).obj ((push f).obj K) :=
  Pi.isoMk fun y' ↦ Limits.Sigma.whiskerEquiv (f := fun x' : {x' // f' x' = y'} ↦ K (g' x'))
    (g := fun x : {x // f x = g y'} ↦ K x) (fibreEquiv comm cart y') fun _ ↦ Iso.refl _

/-- Base change is the identity on the stalks `K_(g' x')`. -/
@[reassoc (attr := simp)]
theorem inc_baseChangeIso (comm : ∀ x', f (g' x') = g (f' x'))
    (cart : ∀ x y', f x = g y' → ∃! x', g' x' = x ∧ f' x' = y') (K : X → V) (x' : X') :
    inc f' ((pull g').obj K) x' ≫ (baseChangeIso comm cart K).hom (f' x') =
      incAt f K (g' x') (comm x') :=
  (Limits.Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)

/-- Base change for a fibre square of sets: `g'^* ⋙ f'_! ≅ f_! ⋙ g^*`. -/
def baseChange (comm : ∀ x', f (g' x') = g (f' x'))
    (cart : ∀ x y', f x = g y' → ∃! x', g' x' = x ∧ f' x' = y') :
    pull (V := V) g' ⋙ push f' ≅ push f ⋙ pull g :=
  NatIso.ofComponents (fun K ↦ baseChangeIso comm cart K) fun {K K'} φ ↦ push_hom_ext fun x' ↦ by
    refine (inc_map_assoc f' ((pull g').map φ) x' _).trans ?_
    refine (congrArg (φ (g' x') ≫ ·) (inc_baseChangeIso comm cart K' x')).trans ?_
    refine Eq.trans ?_ (inc_baseChangeIso_assoc comm cart K x' _).symm
    exact (incAt_map f φ (g' x') (comm x')).symm

end BaseChange

section Projection

variable [MonoidalCategory V]
  [∀ (J : Type w) (B : V), PreservesColimitsOfShape (Discrete J) (tensorRight B)]

/-- The projection formula on families: `f_!(K ⊗ f^* L) ≅ f_! K ⊗ L`. -/
def projectionIso {X Y : Type w} (f : X → Y) (K : X → V) (L : Y → V) :
    (push f).obj (K ⊗ (pull f).obj L) ≅ (push f).obj K ⊗ L :=
  Pi.isoMk fun y ↦ Limits.Sigma.whiskerEquiv (f := fun x : {x // f x = y} ↦ K x ⊗ L (f x))
    (g := fun x : {x // f x = y} ↦ K x ⊗ L y) (Equiv.refl _)
    (fun x ↦ whiskerLeftIso (K x) (eqToIso (congrArg L x.2).symm)) ≪≫
      (PreservesCoproduct.iso (tensorRight (L y)) fun x : {x // f x = y} ↦ K x).symm

/-- The projection formula is the identity on the stalks `K_x ⊗ L_(f x)`. -/
@[reassoc (attr := simp)]
theorem inc_projectionIso {X Y : Type w} (f : X → Y) (K : X → V) (L : Y → V) (x : X) :
    inc f (K ⊗ (pull f).obj L) x ≫ (projectionIso f K L).hom (f x) = inc f K x ▷ L (f x) := by
  refine (Limits.Sigma.ι_comp_map'_assoc _ _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (ι_comp_sigmaComparison (tensorRight (L (f x)))
    (fun x' : {x' // f x' = f x} ↦ K x') ⟨x, rfl⟩)).trans ?_
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  exact whiskerLeft_id _ _

/-- The projection formula is natural in both families. -/
theorem projectionIso_natural {X Y : Type w} (f : X → Y) {K K' : X → V} {L L' : Y → V}
    (φ : K ⟶ K') (ψ : L ⟶ L') :
    (push f).map (φ ⊗ₘ (pull f).map ψ) ≫ (projectionIso f K' L').hom =
      (projectionIso f K L).hom ≫ ((push f).map φ ⊗ₘ ψ) :=
  push_hom_ext fun x ↦ by
    refine (inc_map_assoc f (φ ⊗ₘ (pull f).map ψ) x _).trans ?_
    refine (congrArg ((φ x ⊗ₘ ψ (f x)) ≫ ·) (inc_projectionIso f K' L' x)).trans ?_
    refine Eq.trans ?_ (inc_projectionIso_assoc f K L x _).symm
    change (φ x ⊗ₘ ψ (f x)) ≫ inc f K' x ▷ L' (f x) =
      inc f K x ▷ L (f x) ≫ ((push f).map φ (f x) ⊗ₘ ψ (f x))
    rw [MonoidalCategory.whiskerRight_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_whiskerRight, inc_map]

end Projection

section ProjectionLeft

variable [MonoidalCategory V]
  [∀ (J : Type w) (B : V), PreservesColimitsOfShape (Discrete J) (tensorLeft B)]

/-- The projection formula on families, on the other side: `f_!(f^* L ⊗ K) ≅ L ⊗ f_! K`. -/
def projectionLeftIso {X Y : Type w} (f : X → Y) (L : Y → V) (K : X → V) :
    (push f).obj ((pull f).obj L ⊗ K) ≅ L ⊗ (push f).obj K :=
  Pi.isoMk fun y ↦ Limits.Sigma.whiskerEquiv (f := fun x : {x // f x = y} ↦ L (f x) ⊗ K x)
    (g := fun x : {x // f x = y} ↦ L y ⊗ K x) (Equiv.refl _)
    (fun x ↦ whiskerRightIso (eqToIso (congrArg L x.2).symm) (K x)) ≪≫
      (PreservesCoproduct.iso (tensorLeft (L y)) fun x : {x // f x = y} ↦ K x).symm

/-- The projection formula is the identity on the stalks `L_(f x) ⊗ K_x`. -/
@[reassoc (attr := simp)]
theorem inc_projectionLeftIso {X Y : Type w} (f : X → Y) (L : Y → V) (K : X → V) (x : X) :
    inc f ((pull f).obj L ⊗ K) x ≫ (projectionLeftIso f L K).hom (f x) = L (f x) ◁ inc f K x := by
  refine (Limits.Sigma.ι_comp_map'_assoc _ _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (ι_comp_sigmaComparison (tensorLeft (L (f x)))
    (fun x' : {x' // f x' = f x} ↦ K x') ⟨x, rfl⟩)).trans ?_
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  exact id_whiskerRight _ _

/-- The projection formula on the other side is natural in both families. -/
theorem projectionLeftIso_natural {X Y : Type w} (f : X → Y) {K K' : X → V} {L L' : Y → V}
    (ψ : L ⟶ L') (φ : K ⟶ K') :
    (push f).map ((pull f).map ψ ⊗ₘ φ) ≫ (projectionLeftIso f L' K').hom =
      (projectionLeftIso f L K).hom ≫ (ψ ⊗ₘ (push f).map φ) :=
  push_hom_ext fun x ↦ by
    refine (inc_map_assoc f ((pull f).map ψ ⊗ₘ φ) x _).trans ?_
    refine (congrArg ((ψ (f x) ⊗ₘ φ x) ≫ ·) (inc_projectionLeftIso f L' K' x)).trans ?_
    refine Eq.trans ?_ (inc_projectionLeftIso_assoc f L K x _).symm
    change (ψ (f x) ⊗ₘ φ x) ≫ L' (f x) ◁ inc f K' x =
      L (f x) ◁ inc f K x ≫ (ψ (f x) ⊗ₘ (push f).map φ (f x))
    rw [MonoidalCategory.whiskerLeft_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_whiskerLeft, inc_map]

end ProjectionLeft

/-- `pushComp` is associative. -/
theorem pushComp_assoc {X Y Z W : Type w} (f : X → Y) (g : Y → Z) (h : Z → W) (K : X → V) :
    (pushComp f (h ∘ g)).hom.app K ≫ (pushComp g h).hom.app ((push f).obj K) =
      (pushComp (g ∘ f) h).hom.app K ≫ (push h).map ((pushComp f g).hom.app K) :=
  push_hom_ext fun x ↦ by
    refine (inc_pushCompHom_assoc f (h ∘ g) K x _).trans ?_
    refine (congrArg (inc f K x ≫ ·) (inc_pushCompHom g h ((push f).obj K) (f x))).trans ?_
    refine Eq.trans ?_ (inc_pushCompHom_assoc (g ∘ f) h K x _).symm
    refine Eq.trans ?_ (congrArg (inc (g ∘ f) K x ≫ ·)
      (inc_map h (pushCompHom f g K) (g (f x)))).symm
    exact (inc_pushCompHom_assoc f g K x _).symm

end ComplementaryLemmas.SetSheaves
