import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct.Sanity
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Homotopy.Equiv

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open SSet.SymmetricSpectrum

universe u

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct

noncomputable section

/-- `S⁰` as the constant simplicial set on `Bool`. -/
def boolSSet : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The constant vertex `b` of `S⁰`. -/
def boolPt (b : Bool) : 𝟙_ SSet.{u} ⟶ boolSSet.{u} where
  app _ := TypeCat.ofHom fun _ => ⟨b⟩

/-- The levels of `C`: `S⁰` in level `0`, a point above. -/
def concX (n : ℕ) : SSet.{u} :=
  Nat.casesOn n boolSSet.{u} fun _ => 𝟙_ SSet.{u}

/-- The basepoints of `C`. -/
def concBase (n : ℕ) : 𝟙_ SSet.{u} ⟶ concX.{u} n :=
  Nat.casesOn (motive := fun n => 𝟙_ SSet.{u} ⟶ concX.{u} n) n (boolPt false)
    fun _ => 𝟙 (𝟙_ SSet.{u})

instance (k : SimplexCategoryᵒᵖ) : Subsingleton ((𝟙_ SSet.{u}).obj k) := ⟨fun _ _ => rfl⟩

/-- Two maps into `𝟙_ SSet` agree. -/
theorem hom_unit_ext {W : SSet.{u}} (f g : W ⟶ 𝟙_ SSet.{u}) : f = g :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _)

/-- The symmetric spectrum `C`: `S⁰` in level `0`, the point in every level `n ≥ 1`. -/
def C : SSet.SymmetricSpectrum.{u} where
  X := concX
  base := concBase
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ _ := toUnit _
  σ_base _ := hom_unit_ext _ _
  σ_boundary _ := hom_unit_ext _ _
  equivariant n m γ τ k x v := by
    cases m with
    | zero => rfl
    | succ m => exact Subsingleton.elim (α := (𝟙_ SSet.{u}).obj k) _ _

/-- The product `S⁰ × S⁰ → S⁰`, `(x, y) ↦ x ∧ y`. -/
def andMap : boolSSet.{u} ⊗ boolSSet.{u} ⟶ boolSSet.{u} where
  app _ := TypeCat.ofHom fun xy => ⟨xy.1.down && xy.2.down⟩

/-- The section `x ↦ (x, 1)` of `andMap`. -/
def sec : boolSSet.{u} ⟶ boolSSet.{u} ⊗ boolSSet.{u} :=
  lift (𝟙 _) (toUnit _ ≫ boolPt true)

theorem sec_andMap : sec.{u} ≫ andMap.{u} = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨b⟩ := (x : ULift Bool)
    cases b <;> rfl)

/-- An equation of simplicial maps, read on a simplex. -/
theorem elem {W Z : SSet.{u}} {f g : W ⟶ Z} (h : f = g) (k : SimplexCategoryᵒᵖ) (x : W.obj k) :
    f.app k x = g.app k x := by
  rw [h]

/-- A map that factors through the point, followed by a based map, is the based map. -/
theorem comp_toUnit_comp {W W' Z : SSet.{u}} (f : W ⟶ W') (b : 𝟙_ SSet.{u} ⟶ Z) :
    f ≫ toUnit W' ≫ b = toUnit W ≫ b := by
  rw [← Category.assoc, comp_toUnit]

/-- The source `((S⁰ × S⁰) × Δ[1]) × Δ[1]` of the homotopy `H₀,₀`. -/
abbrev HSrc : SSet.{u} := ((C.{u}.X 0 ⊗ C.{u}.X 0) ⊗ Δ[1]) ⊗ Δ[1]

/-- The pieces of `HSrc` that every homotopy bimorphism sends to the basepoint (the two
basepoints of `S⁰`, the boundary of the circle coordinate, the two ends of the homotopy). -/
abbrev HColl : SSet.{u} :=
  (((𝟙_ SSet.{u} ⊗ C.{u}.X 0) ⊗ Δ[1]) ⊗ Δ[1]) ⨿ ((((C.{u}.X 0 ⊗ 𝟙_ SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⨿
    ((((C.{u}.X 0 ⊗ C.{u}.X 0) ⊗ ∂Δ[1]) ⊗ Δ[1]) ⨿
      (((C.{u}.X 0 ⊗ C.{u}.X 0) ⊗ Δ[1]) ⨿ ((C.{u}.X 0 ⊗ C.{u}.X 0) ⊗ Δ[1]))))

/-- The inclusion of the collapsed pieces. -/
def hColl : HColl.{u} ⟶ HSrc.{u} :=
  coprod.desc (((C.base 0 ▷ C.X 0) ▷ Δ[1]) ▷ Δ[1]) (coprod.desc (((C.X 0 ◁ C.base 0) ▷ Δ[1]) ▷ Δ[1])
    (coprod.desc (((C.X 0 ⊗ C.X 0) ◁ (∂Δ[1]).ι) ▷ Δ[1]) (coprod.desc SSet.ι₀ SSet.ι₁)))

/-- Level `1` of `C ∧^h C`: `HSrc` with the collapsed pieces identified to the basepoint. -/
def Q1 : SSet.{u} := pushout hColl.{u} (toUnit HColl.{u})

/-- The levels of `C ∧^h C`. -/
def chX (n : ℕ) : SSet.{u} := match n with
  | 0 => boolSSet.{u}
  | 1 => Q1.{u}
  | _ + 2 => 𝟙_ SSet.{u}

/-- The basepoints of `C ∧^h C`. -/
def chBase (n : ℕ) : 𝟙_ SSet.{u} ⟶ chX.{u} n := match n with
  | 0 => boolPt false
  | 1 => pushout.inr _ _
  | _ + 2 => 𝟙 _

instance (n : ℕ) (k : SimplexCategoryᵒᵖ) : Subsingleton ((chX.{u} (n + 2)).obj k) :=
  inferInstanceAs (Subsingleton ((𝟙_ SSet.{u}).obj k))

/-- The homotopy smash product `C ∧^h C`, as a symmetric spectrum: trivial actions, constant
structure maps. -/
def chSp : SSet.SymmetricSpectrum.{u} where
  X := chX
  base := chBase
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ n := toUnit _ ≫ chBase (n + 1)
  σ_base _ := comp_toUnit_comp _ _
  σ_boundary _ := comp_toUnit_comp _ _
  equivariant n m γ τ k x v := by
    cases m <;> rfl

/-- The components `b_{p,q}` of the universal homotopy bimorphism: `∧` on `S⁰` in
bidegree `(0, 0)`, the basepoint otherwise. -/
def ιB (p q k : ℕ) (h : p + q = k) : C.{u}.X p ⊗ C.{u}.X q ⟶ chX.{u} k := match p, q, k, h with
  | 0, 0, 0, _ => andMap
  | _, _, k + 1, _ => toUnit _ ≫ chBase (k + 1)
  | p + 1, _, 0, h => absurd h (by omega)
  | 0, q + 1, 0, h => absurd h (by omega)

theorem ιB_succ (p q k : ℕ) (h : p + q = k + 1) :
    ιB.{u} p q (k + 1) h = toUnit _ ≫ chBase (k + 1) := by
  cases p <;> cases q <;> rfl

/-- The homotopies `H_{p,q}` (see the module doc). -/
def ιHom (p q : ℕ) : ((C.{u}.X p ⊗ C.{u}.X q) ⊗ Δ[1]) ⊗ Δ[1] ⟶ chX.{u} (p + q + 1) :=
  match p, q with
  | 0, 0 => pushout.inl _ _
  | _, _ => toUnit _ ≫ chBase _

theorem ιHom_of_ne (p q : ℕ) (h : p ≠ 0 ∨ q ≠ 0) :
    ιHom.{u} p q = toUnit _ ≫ chBase (p + q + 1) := by
  rcases p with _ | p <;> rcases q with _ | q
  · simp at h
  all_goals rfl

theorem cond_coll : hColl.{u} ≫ pushout.inl _ _ = toUnit _ ≫ chBase.{u} 1 :=
  pushout.condition

/-- Read off the left summand of a map out of a coproduct that is based. -/
theorem via_inl {A B W Z : SSet.{u}} {f : A ⟶ W} {g : B ⟶ W} {h : W ⟶ Z}
    {b : 𝟙_ SSet.{u} ⟶ Z} (e : coprod.desc f g ≫ h = toUnit _ ≫ b) : f ≫ h = toUnit _ ≫ b :=
  (coprod.inl_desc_assoc f g h).symm.trans ((coprod.inl ≫= e).trans (comp_toUnit_comp _ _))

/-- Read off the right summand of a map out of a coproduct that is based. -/
theorem via_inr {A B W Z : SSet.{u}} {f : A ⟶ W} {g : B ⟶ W} {h : W ⟶ Z}
    {b : 𝟙_ SSet.{u} ⟶ Z} (e : coprod.desc f g ≫ h = toUnit _ ≫ b) : g ≫ h = toUnit _ ≫ b :=
  (coprod.inr_desc_assoc f g h).symm.trans ((coprod.inr ≫= e).trans (comp_toUnit_comp _ _))

/-- Two composites ending in the same based map through the point agree. -/
theorem comp2_toUnit_comp {W W' W'' Z : SSet.{u}} (f : W ⟶ W') (g : W' ⟶ W'')
    (b : 𝟙_ SSet.{u} ⟶ Z) : f ≫ g ≫ toUnit W'' ≫ b = toUnit W ≫ b := by
  rw [comp_toUnit_comp, comp_toUnit_comp]

/-- A composite of four maps followed by a based map through the point. -/
theorem comp4_based {W₀ W₁ W₂ W₃ W₄ Z : SSet.{u}} (f₁ : W₀ ⟶ W₁) (f₂ : W₁ ⟶ W₂)
    (f₃ : W₂ ⟶ W₃) (f₄ : W₃ ⟶ W₄) (g : W₄ ⟶ Z) (b : 𝟙_ SSet.{u} ⟶ Z)
    (hg : g = toUnit W₄ ≫ b) : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ g = toUnit W₀ ≫ b := by
  subst hg
  rw [comp_toUnit_comp, comp_toUnit_comp, comp_toUnit_comp, comp_toUnit_comp]

theorem coll_left : (((C.base 0 ▷ C.X 0) ▷ Δ[1]) ▷ Δ[1]) ≫ pushout.inl hColl.{u} _ =
    toUnit _ ≫ chBase.{u} 1 :=
  via_inl cond_coll

theorem coll_right : (((C.X 0 ◁ C.base 0) ▷ Δ[1]) ▷ Δ[1]) ≫ pushout.inl hColl.{u} _ =
    toUnit _ ≫ chBase.{u} 1 :=
  via_inl (via_inr cond_coll)

theorem coll_boundary : (((C.X 0 ⊗ C.X 0) ◁ (∂Δ[1]).ι) ▷ Δ[1]) ≫ pushout.inl hColl.{u} _ =
    toUnit _ ≫ chBase.{u} 1 :=
  via_inl (via_inr (via_inr cond_coll))

theorem coll_zero : SSet.ι₀ ≫ pushout.inl hColl.{u} _ = toUnit _ ≫ chBase.{u} 1 :=
  via_inl (via_inr (via_inr (via_inr cond_coll)))

theorem coll_one : SSet.ι₁ ≫ pushout.inl hColl.{u} _ = toUnit _ ≫ chBase.{u} 1 :=
  via_inr (via_inr (via_inr (via_inr cond_coll)))

theorem chSp_σ (n : ℕ) : chSp.{u}.σ n = toUnit _ ≫ chBase (n + 1) := rfl

/-- The universal homotopy bimorphism `ι : (C, C) → C ∧^h C`: `b₀,₀ = ∧ : S⁰ × S⁰ → S⁰` and
`H₀,₀` the quotient map onto the `2`-sphere in level `1`. -/
def cSmashHIota : HomotopyBimorphism C.{u} C.{u} chSp.{u} where
  b := ιB
  base_left p q k h := by
    cases k with
    | succ k => exact (congrArg _ (ιB_succ p q k h)).trans (comp_toUnit_comp _ _)
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  base_right p q k h := by
    cases k with
    | succ k => exact (congrArg _ (ιB_succ p q k h)).trans (comp_toUnit_comp _ _)
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      refine NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, _⟩ => ?_)
      cases x <;> rfl
  equivariant _ _ _ _ _ _ :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  σ_right p q := (congrArg _ (ιB_succ p (q + 1) (p + q) rfl)).trans
    ((comp_toUnit_comp _ _).trans (comp2_toUnit_comp _ _ _).symm)
  H := ιHom
  H_zero p q := by
    rcases p with _ | p <;> rcases q with _ | q
    · exact coll_zero.trans (comp_toUnit_comp _ _).symm
    all_goals exact (comp_toUnit_comp _ _).trans (comp_toUnit_comp _ _).symm
  H_one p q := by
    refine Eq.trans ?_ (comp4_based _ _ _ _ _ (chBase.{u} (p + q + 1))
      (Category.comp_id (toUnit _ ≫ chBase.{u} (p + q + 1)))).symm
    rcases p with _ | p <;> rcases q with _ | q
    · exact coll_one
    all_goals exact comp_toUnit_comp _ _
  H_base_left p q := by
    rcases p with _ | p <;> rcases q with _ | q
    · exact coll_left
    all_goals exact comp_toUnit_comp _ _
  H_base_right p q := by
    rcases p with _ | p <;> rcases q with _ | q
    · exact coll_right
    all_goals exact comp_toUnit_comp _ _
  H_boundary p q := by
    rcases p with _ | p <;> rcases q with _ | q
    · exact coll_boundary
    all_goals exact comp_toUnit_comp _ _
  H_equivariant _ _ _ _ :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  H_σ p q := by
    obtain ⟨n, hn⟩ : ∃ n, p + (q + 1) + 1 = n + 2 := ⟨p + q, by omega⟩
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    have : Subsingleton ((chX.{u} (p + (q + 1) + 1)).obj k) := by
      rw [hn]
      infer_instance
    exact @Subsingleton.elim _ this _ _

/-- A map out of a coproduct whose two restrictions are based is based. -/
theorem desc_based {A B W Z : SSet.{u}} {f : A ⟶ W} {g : B ⟶ W} {h : W ⟶ Z}
    {b : 𝟙_ SSet.{u} ⟶ Z} (hf : f ≫ h = toUnit _ ≫ b) (hg : g ≫ h = toUnit _ ≫ b) :
    coprod.desc f g ≫ h = toUnit _ ≫ b :=
  coprod.hom_ext (by rw [coprod.inl_desc_assoc, hf, comp_toUnit_comp])
    (by rw [coprod.inr_desc_assoc, hg, comp_toUnit_comp])

/-- Whiskering a composite. -/
theorem whisker_assoc_eq {A B Z' Z W : SSet.{u}} (s : A ⟶ B) (g : B ⟶ Z') (σ : Z' ⊗ W ⟶ Z) :
    (s ▷ W) ≫ (g ▷ W) ≫ σ = ((s ≫ g) ▷ W) ≫ σ := by
  rw [comp_whiskerRight, Category.assoc]

/-- Precomposing a based map with a whiskered map keeps it based. -/
theorem whisker_comp_based {A B Z' Z W : SSet.{u}} (s : A ⟶ B) (g : B ⟶ Z') (σ : Z' ⊗ W ⟶ Z)
    (b : 𝟙_ SSet.{u} ⟶ Z) (h : (g ▷ W) ≫ σ = toUnit _ ≫ b) :
    ((s ≫ g) ▷ W) ≫ σ = toUnit _ ≫ b := by
  rw [← whisker_assoc_eq, h, comp_toUnit_comp]

theorem whisk3_left (Y W V : SSet.{u}) : ((𝟙 (𝟙_ SSet.{u}) ▷ Y) ▷ W) ▷ V = 𝟙 _ := by
  rw [id_whiskerRight, id_whiskerRight, id_whiskerRight]

theorem whisk3_right (X W V : SSet.{u}) : ((X ◁ 𝟙 (𝟙_ SSet.{u})) ▷ W) ▷ V = 𝟙 _ := by
  rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, id_whiskerRight]

/-- A map out of `pushout g (toUnit A) ⊗ W` is based once it is based on both legs. -/
theorem pushout_whisker_based {A T W Z : SSet.{u}} (g : A ⟶ T)
    (φ : pushout g (toUnit A) ⊗ W ⟶ Z) (b : 𝟙_ SSet.{u} ⟶ Z)
    (h₁ : (pushout.inl g (toUnit A) ▷ W) ≫ φ = toUnit _ ≫ b)
    (h₂ : (pushout.inr g (toUnit A) ▷ W) ≫ φ = toUnit _ ≫ b) : φ = toUnit _ ≫ b := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, w⟩ => ?_)
  rcases Types.eq_or_eq_of_isPushout
    ((IsPushout.of_hasPushout g (toUnit A)).map ((evaluation _ _).obj k)) x with
    ⟨x₂, rfl⟩ | ⟨x₃, rfl⟩
  · exact elem h₁ k (x₂, w)
  · exact elem h₂ k (x₃, w)

/-- An automorphism of a level fixes the basepoint, so it can be cancelled. -/
theorem cancel_act {W : SSet.{u}} (Z : SSet.SymmetricSpectrum.{u}) {n : ℕ} (Y : W ⟶ Z.X n)
    (γ : Equiv.Perm (Fin n)) (h : Y ≫ (Z.act n γ).hom = toUnit _ ≫ Z.base n) :
    Y = toUnit _ ≫ Z.base n :=
  let e : Z.X n ≅ Z.X n := Z.act n γ
  ((Iso.eq_comp_inv e).mpr h).trans ((Category.assoc _ _ _).trans
    (congrArg _ ((Iso.comp_inv_eq e).mpr (Z.act_base n γ).symm)))

variable {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism C.{u} C.{u} Z)

theorem hb_one_zero : c.b (0 + 1) 0 (0 + 0 + 1) (Nat.add_right_comm 0 1 0) =
    toUnit _ ≫ Z.base (0 + 0 + 1) :=
  (Category.id_comp _).symm.trans ((congrArg (· ≫ c.b _ _ _ _)
    (id_whiskerRight (𝟙_ SSet.{u}) (C.X 0)).symm).trans (c.base_left _ _ _ _))

theorem hb_zero_one : c.b 0 (0 + 1) (0 + 0 + 1) rfl = toUnit _ ≫ Z.base (0 + 0 + 1) :=
  (Category.id_comp _).symm.trans ((congrArg (· ≫ c.b _ _ _ _)
    (MonoidalCategory.whiskerLeft_id (C.X 0) (𝟙_ SSet.{u})).symm).trans (c.base_right _ _ _ _))

theorem key0 : (c.b 0 0 (0 + 0) rfl ▷ Δ[1]) ≫ Z.σ (0 + 0) = toUnit _ ≫ Z.base 1 :=
  ((Iso.inv_comp_eq _).mp (((congrArg (_ ≫ ·) (hb_zero_one c)).symm.trans
    (c.σ_right 0 0)).symm)).trans (comp2_toUnit_comp _ _ _)

theorem hH_zero_one : c.H 0 (0 + 1) = toUnit _ ≫ Z.base (0 + (0 + 1) + 1) :=
  (Category.id_comp _).symm.trans ((congrArg (· ≫ c.H _ _)
    (whisk3_right (C.X 0) Δ[1] Δ[1]).symm).trans (c.H_base_right _ _))

theorem key1 : (c.H 0 0 ▷ Δ[1]) ≫ Z.σ 1 = toUnit _ ≫ Z.base 2 :=
  cancel_act Z _ _ (((Category.assoc _ _ _).trans (c.H_σ 0 0).symm).trans
    ((congrArg (_ ≫ ·) (hH_zero_one c)).trans (comp_toUnit_comp _ _)))

theorem hOne : SSet.ι₁ ≫ c.H 0 0 = toUnit _ ≫ Z.base 1 := by
  refine (c.H_one 0 0).trans (comp4_based _ _ _ _ _ _ ?_)
  exact (congrArg (· ≫ _) (hb_one_zero c)).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Z.act_base _ _)))

theorem condZ : hColl.{u} ≫ c.H 0 0 = toUnit _ ≫ Z.base 1 :=
  desc_based (c.H_base_left 0 0) (desc_based (c.H_base_right 0 0) (desc_based (c.H_boundary 0 0)
    (desc_based ((c.H_zero 0 0).trans (key0 c)) (hOne c))))

/-- The levels of the map `C ∧^h C → Z` induced by a homotopy bimorphism. -/
def descApp (n : ℕ) : chX.{u} n ⟶ Z.X n := match n with
  | 0 => sec ≫ c.b 0 0 0 rfl
  | 1 => pushout.desc (c.H 0 0) (Z.base 1) (condZ c)
  | n + 2 => toUnit _ ≫ Z.base (n + 2)

theorem descApp_base (n : ℕ) : chBase n ≫ descApp c n = Z.base n := by
  match n with
  | 0 =>
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact elem (c.base_left 0 0 0 rfl) k (x, (ULift.up true : ULift Bool))
  | 1 => exact pushout.inr_desc _ _ _
  | n + 2 =>
    exact (comp_toUnit_comp _ _).trans
      ((congrArg (· ≫ Z.base (n + 2)) (toUnit_unit (C := SSet.{u}))).trans (Category.id_comp _))

theorem descApp_act (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    (chSp.{u}.act n γ).hom ≫ descApp c n = descApp c n ≫ (Z.act n γ).hom := by
  match n with
  | 0 =>
    obtain rfl : γ = 1 := Subsingleton.elim _ _
    rw [map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | 1 =>
    obtain rfl : γ = 1 := Subsingleton.elim _ _
    rw [map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | n + 2 =>
    exact (Category.id_comp _).trans ((congrArg (toUnit _ ≫ ·) (Z.act_base _ γ)).symm.trans
      (Category.assoc _ _ _).symm)

theorem descApp_σ (n : ℕ) :
    chSp.{u}.σ n ≫ descApp c (n + 1) = (descApp c n ▷ Δ[1]) ≫ Z.σ n := by
  refine ((Category.assoc _ _ _).trans (congrArg _ (descApp_base c (n + 1)))).trans ?_
  symm
  match n with
  | 0 => exact whisker_comp_based sec _ _ _ (key0 c)
  | 1 =>
    refine pushout_whisker_based _ _ _ ?_ ?_
    · exact (whisker_assoc_eq _ _ _).trans ((congrArg (fun t => (t ▷ Δ[1]) ≫ Z.σ 1)
        (pushout.inl_desc _ _ _)).trans (key1 c))
    · exact (whisker_assoc_eq _ _ _).trans ((congrArg (fun t => (t ▷ Δ[1]) ≫ Z.σ 1)
        (pushout.inr_desc _ _ _)).trans (Z.σ_base 1))
  | n + 2 => exact whisker_comp_based _ _ _ _ (Z.σ_base _)

/-- The map `C ∧^h C → Z` induced by a homotopy bimorphism `(C, C) → Z`. -/
def desc : chSp.{u} ⟶ Z where
  app := descApp c
  base := descApp_base c
  act := descApp_act c
  σ := descApp_σ c

theorem fac_b_desc (p q k : ℕ) (h : p + q = k) :
    cSmashHIota.{u}.b p q k h ≫ (desc c).app k = c.b p q k h := by
  cases k with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, ⟨y⟩⟩ => ?_)
    have hl := fun y => elem (c.base_left 0 0 0 rfl) k (⟨⟩, (ULift.up y : ULift Bool))
    have hr := elem (c.base_right 0 0 0 rfl) k ((ULift.up true : ULift Bool), ⟨⟩)
    cases x <;> cases y
    · exact (hl true).trans (hl false).symm
    · exact (hl true).trans (hl true).symm
    · exact (hl true).trans hr.symm
    · rfl
  | succ k =>
    refine (congrArg (· ≫ _) (ιB_succ p q k h)).trans ((Category.assoc _ _ _).trans
      ((congrArg _ (descApp_base c (k + 1))).trans ?_))
    rcases p with _ | p
    · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have e : (C.X 0 ◁ C.base (q + 1)) = 𝟙 _ := MonoidalCategory.whiskerLeft_id _ _
      exact ((Category.id_comp _).symm.trans ((congrArg (· ≫ c.b 0 (q + 1) (k + 1) h)
        e.symm).trans (c.base_right 0 (q + 1) (k + 1) h))).symm
    · have e : (C.base (p + 1) ▷ C.X q) = 𝟙 _ := id_whiskerRight _ _
      exact ((Category.id_comp _).symm.trans ((congrArg (· ≫ c.b (p + 1) q (k + 1) h)
        e.symm).trans (c.base_left (p + 1) q (k + 1) h))).symm

theorem fac_H_desc (p q : ℕ) :
    cSmashHIota.{u}.H p q ≫ (desc c).app (p + q + 1) = c.H p q := by
  rcases p with _ | p
  · rcases q with _ | q
    · exact pushout.inl_desc _ _ _
    have hι : cSmashHIota.{u}.H 0 (q + 1) = toUnit _ ≫ chBase (0 + (q + 1) + 1) :=
      ιHom_of_ne _ _ (by simp)
    have e : ((C.X 0 ◁ C.base (q + 1)) ▷ Δ[1]) ▷ Δ[1] = 𝟙 _ := whisk3_right _ _ _
    exact (congrArg (· ≫ _) hι).trans ((Category.assoc _ _ _).trans
      ((congrArg _ (descApp_base c _)).trans ((Category.id_comp _).symm.trans
        ((congrArg (· ≫ c.H 0 (q + 1)) e.symm).trans (c.H_base_right 0 (q + 1)))).symm))
  · have hι : cSmashHIota.{u}.H (p + 1) q = toUnit _ ≫ chBase (p + 1 + q + 1) :=
      ιHom_of_ne _ _ (by simp)
    have e : ((C.base (p + 1) ▷ C.X q) ▷ Δ[1]) ▷ Δ[1] = 𝟙 _ := whisk3_left _ _ _
    exact (congrArg (· ≫ _) hι).trans ((Category.assoc _ _ _).trans
      ((congrArg _ (descApp_base c _)).trans ((Category.id_comp _).symm.trans
        ((congrArg (· ≫ c.H (p + 1) q) e.symm).trans (c.H_base_left (p + 1) q))).symm))

/-- Maps out of `A` agree once they agree after a split epimorphism onto `A`. -/
theorem ext_of_section {A B Z : SSet.{u}} (s : A ⟶ B) (m : B ⟶ A) (hs : s ≫ m = 𝟙 _)
    (f g : A ⟶ Z) (h : m ≫ f = m ≫ g) : f = g := by
  rw [← Category.id_comp f, ← hs, Category.assoc, h, ← Category.assoc, hs, Category.id_comp]

end

/-- The homotopy smash product `C ∧^h C` of the spectrum `C = (S⁰, ∗, ∗, …)` with itself: `S⁰`,
a `2`-sphere (`S⁰ ∧ S⁰ ∧ S¹ ∧ I/∂I`), then points; the universal homotopy bimorphism is
`cSmashHIota`, and every homotopy bimorphism `(C, C) → Z` factors uniquely through it. -/
noncomputable def cHomotopySmash : HomotopySmashProduct C.{u} C.{u} where
  obj := chSp
  ι := cSmashHIota
  desc c := desc c
  fac_b c p q k h := fac_b_desc c p q k h
  fac_H c p q := fac_H_desc c p q
  hom_ext {Z} f g hb hH := by
    refine Hom.ext (funext fun n => ?_)
    match n with
    | 0 =>
      exact ext_of_section sec andMap sec_andMap _ _ (hb 0 0 0 rfl)
    | 1 => exact pushout.hom_ext (hH 0 0) ((f.base 1).trans (g.base 1).symm)
    | n + 2 =>
      exact (Category.id_comp _).symm.trans ((f.base (n + 2)).trans ((g.base (n + 2)).symm.trans
        (Category.id_comp _)))

section TopDerived

open HomotopicalAlgebra

/-- The homotopy equivalences of topological spaces. -/
def homotopyEquivalences : MorphismProperty TopCat.{0} :=
  fun X Y f => ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f.hom

instance : homotopyEquivalences.ContainsIdentities :=
  ⟨fun X => ⟨ContinuousMap.HomotopyEquiv.refl X, rfl⟩⟩

theorem homotopyEquivalences_whiskerRight {X X' : TopCat.{0}} (f : X ⟶ X')
    (hf : homotopyEquivalences f) (Y : TopCat.{0}) : homotopyEquivalences (f ▷ Y) := by
  obtain ⟨e, he⟩ := hf
  refine ⟨e.prodCongr (ContinuousMap.HomotopyEquiv.refl Y), ContinuousMap.ext fun p => ?_⟩
  exact Prod.ext (DFunLike.congr_fun he p.1) rfl

theorem homotopyEquivalences_whiskerLeft (X : TopCat.{0}) {Y Y' : TopCat.{0}} (f : Y ⟶ Y')
    (hf : homotopyEquivalences f) : homotopyEquivalences (X ◁ f) := by
  obtain ⟨e, he⟩ := hf
  refine ⟨(ContinuousMap.HomotopyEquiv.refl X).prodCongr e, ContinuousMap.ext fun p => ?_⟩
  exact Prod.ext rfl (DFunLike.congr_fun he p.2)

/-- The cartesian product of spaces sends pairs of homotopy equivalences to homotopy
equivalences, so it descends to the localization. -/
theorem product_inverts : (homotopyEquivalences.prod homotopyEquivalences).IsInvertedBy
    (Functor.uncurry.obj (curriedTensor TopCat.{0}) ⋙ homotopyEquivalences.Q) := by
  rintro ⟨X₁, X₂⟩ ⟨Y₁, Y₂⟩ ⟨f₁, f₂⟩ ⟨h₁, h₂⟩
  have := Localization.inverts homotopyEquivalences.Q homotopyEquivalences _
    (homotopyEquivalences_whiskerRight f₁ h₁ X₂)
  have := Localization.inverts homotopyEquivalences.Q homotopyEquivalences _
    (homotopyEquivalences_whiskerLeft Y₁ f₂ h₂)
  change IsIso (homotopyEquivalences.Q.map ((f₁ ▷ X₂) ≫ (Y₁ ◁ f₂)))
  rw [Functor.map_comp]
  infer_instance

/-- The derived cartesian product `×^L` on the homotopy category of spaces (`TopCat` localized
at the homotopy equivalences): the functor induced by `×` on the localization, with the canonical
isomorphism as counit, is a total left derived functor of `×`. -/
noncomputable def topDerivedProduct :
    DerivedSmashProduct homotopyEquivalences.Q homotopyEquivalences (curriedTensor TopCat.{0}) :=
  ⟨_, (Localization.fac _ product_inverts
      (homotopyEquivalences.Q.prod homotopyEquivalences.Q)).hom,
    Functor.isLeftDerivedFunctor_of_inverts (homotopyEquivalences.prod homotopyEquivalences) _ _⟩

end TopDerived

namespace FreeSpectrum

noncomputable section

/-- Transport a simplex along an equality of levels. -/
def castX (Y : SSet.SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) {k : SimplexCategoryᵒᵖ}
    (x : (Y.X a).obj k) : (Y.X b).obj k :=
  h ▸ x

/-- Elementwise form of an equation of maps of simplicial sets. -/
theorem el {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    f.app k x = g.app k x := by rw [h]

/-- Elementwise naturality of a map of simplicial sets. -/
theorem nat_el {X Y : SSet.{u}} (φ : X ⟶ Y) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : X.obj k) : Y.map θ (φ.app k x) = φ.app k' (X.map θ x) :=
  (NatTrans.naturality_apply φ θ x).symm

/-- Iterated structure maps are natural. -/
theorem iter_map (E : SSet.SymmetricSpectrum.{u}) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (n : ℕ) :
    ∀ (m : ℕ) (x : (E.X n).obj k) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    (E.X (n + m)).map θ (iterStructureMap E.σ n k m x v) =
      iterStructureMap E.σ n k' m ((E.X n).map θ x) (fun i => (Δ[1] : SSet.{u}).map θ (v i)) := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m iht =>
    intro x v
    have ih := iht x (Fin.init v)
    change (E.X (n + m + 1)).map θ ((E.σ (n + m)).app k ⟨_, _⟩) =
      (E.σ (n + m)).app k' ⟨_, _⟩
    refine (nat_el (E.σ (n + m)) θ _).trans ?_
    exact congrArg (fun y => (E.σ (n + m)).app k' ⟨y, (Δ[1] : SSet.{u}).map θ (v (Fin.last m))⟩)
      ih

/-- Maps of spectra commute with iterated structure maps. -/
theorem hom_iter {E F : SSet.SymmetricSpectrum.{u}} (h : E ⟶ F) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    ∀ (m : ℕ) (x : (E.X n).obj k) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    (Hom.app h (n + m)).app k (iterStructureMap E.σ n k m x v) =
      iterStructureMap F.σ n k m ((Hom.app h n).app k x) v := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m iht =>
    intro x v
    have ih := iht x (Fin.init v)
    have e := el (Hom.σ h (n + m)) k ⟨iterStructureMap E.σ n k m x (Fin.init v), v (Fin.last m)⟩
    change (Hom.app h (n + m + 1)).app k ((E.σ (n + m)).app k ⟨_, _⟩) = (F.σ (n + m)).app k ⟨_, _⟩
    refine e.trans ?_
    exact congrArg (fun y => (F.σ (n + m)).app k ⟨y, v (Fin.last m)⟩) ih

/-- The action of a product, elementwise. -/
theorem act_mul_apply (Y : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ δ : Equiv.Perm (Fin n))
    (k : SimplexCategoryᵒᵖ) (x : (Y.X n).obj k) :
    (Y.act n (γ * δ)).hom.app k x = (Y.act n γ).hom.app k ((Y.act n δ).hom.app k x) := by
  rw [map_mul]
  rfl

/-- The identity permutation acts trivially, elementwise. -/
theorem act_one_apply (Y : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (Y.X n).obj k) : (Y.act n 1).hom.app k x = x := by
  rw [map_one]
  rfl

variable (A : SymmetricSequence PointedSSet.{u})

/-- A generating simplex `γ · σ^q(a, v)` of level `n` of the free spectrum. -/
structure Raw (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u where
  p : ℕ
  q : ℕ
  h : p + q = n
  γ : Equiv.Perm (Fin n)
  a : (A.obj ⟨p⟩).right.obj k
  v : Fin q → (Δ[1] : SSet.{u}).obj k

variable {A}

/-- The value of a generating simplex under the map induced by `f : A → U Y`. -/
def evr {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (t : Raw A n k) : (Y.X n).obj k :=
  (Y.act n t.γ).hom.app k (castX Y t.h
    (iterStructureMap Y.σ t.p k t.q ((f.app ⟨t.p⟩).right.app k t.a) t.v))

variable (A) in
/-- Two generating simplices are identified when every map out of `A` agrees on them. -/
def Rel (n : ℕ) (k : SimplexCategoryᵒᵖ) (s t : Raw A n k) : Prop :=
  ∀ (Y : SSet.SymmetricSpectrum.{u}) (f : A ⟶ toSymmetricSequence.obj Y), evr f s = evr f t

/-- The simplicial operators on generating simplices. -/
def Raw.map {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw A n k) : Raw A n k' :=
  ⟨t.p, t.q, t.h, t.γ, (A.obj ⟨t.p⟩).right.map θ t.a, fun i => (Δ[1] : SSet.{u}).map θ (t.v i)⟩

/-- `evr f` commutes with the simplicial operators. -/
theorem evr_map {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw A n k) :
    evr f (t.map θ) = (Y.X n).map θ (evr f t) := by
  obtain ⟨p, q, rfl, γ, a, v⟩ := t
  refine Eq.trans ?_ (nat_el (Y.act (p + q) γ).hom θ _).symm
  refine congrArg (fun y => (Y.act (p + q) γ).hom.app k' y) ?_
  refine Eq.trans ?_ (iter_map Y θ p q _ v).symm
  exact congrArg (fun y => iterStructureMap Y.σ p k' q y _) (nat_el (f.app ⟨p⟩).right θ a).symm

/-- `X.map (𝟙 k)` is the identity, elementwise. -/
theorem map_id_el (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) (x : X.obj k) : X.map (𝟙 k) x = x := by
  simp

/-- `X.map (θ ≫ θ')`, elementwise. -/
theorem map_comp_el (X : SSet.{u}) {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'')
    (x : X.obj k) : X.map (θ ≫ θ') x = X.map θ' (X.map θ x) := by
  simp

variable (A) in
/-- Level `n` of the free spectrum `S ⊗ A`. -/
def fLevel (n : ℕ) : SSet.{u} where
  obj k := Quot (Rel A n k)
  map θ := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.map θ)) fun s t hst =>
    Quot.sound fun Y f => by rw [evr_map, evr_map, hst Y f])
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact (Quot.sound (r := Rel A n k) (a := t.map (𝟙 k)) (b := t) fun Y f => by
      rw [evr_map, map_id_el])
  map_comp {k k' k''} θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact (Quot.sound (r := Rel A n k'') (a := t.map (θ ≫ θ')) (b := (t.map θ).map θ') fun Y f => by
      rw [evr_map, evr_map, evr_map, map_comp_el])

/-- Maps out of a level of `S ⊗ A` are determined on generators. -/
theorem fLevel_hom_ext {n : ℕ} {Z : SSet.{u}} {f g : fLevel A n ⟶ Z}
    (h : ∀ k (t : Raw A n k), f.app k (Quot.mk _ t) = g.app k (Quot.mk _ t)) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => exact h k t)

/-- The map `S ⊗ A → Y` induced by `f : A → U Y`, on simplices. -/
def evQ {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (x : (fLevel A n).obj k) : (Y.X n).obj k :=
  Quot.lift (evr f) (fun _ _ h => h Y f) x

/-- Two simplices of `S ⊗ A` agreeing under every induced map are equal. -/
theorem level_ext {n : ℕ} {k : SimplexCategoryᵒᵖ} (x y : (fLevel A n).obj k)
    (h : ∀ (Y : SSet.SymmetricSpectrum.{u}) (f : A ⟶ toSymmetricSequence.obj Y),
      evQ f x = evQ f y) : x = y := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound h

/-- `evQ f` commutes with the simplicial operators. -/
theorem evQ_map {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x : (fLevel A n).obj k) :
    evQ f ((fLevel A n).map θ x) = (Y.X n).map θ (evQ f x) := by
  induction x using Quot.ind with | mk t => exact evr_map f θ t

/-- The basepoint of level `n`. -/
def baseRaw (n : ℕ) {k : SimplexCategoryᵒᵖ} (s : (𝟙_ SSet.{u}).obj k) : Raw A n k :=
  ⟨n, 0, rfl, 1, (A.obj ⟨n⟩).hom.app k s, Fin.elim0⟩

/-- `evr f` sends the basepoint to the basepoint. -/
theorem evr_base {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) (n : ℕ)
    {k : SimplexCategoryᵒᵖ} (s : (𝟙_ SSet.{u}).obj k) :
    evr f (baseRaw (A := A) n s) = (Y.base n).app k s :=
  (act_one_apply Y n k _).trans (el (Under.w (f.app ⟨n⟩)) k s)

/-- The basepoint of level `n`, as a map. -/
def baseF (n : ℕ) : 𝟙_ SSet.{u} ⟶ fLevel A n where
  app k := TypeCat.ofHom fun s => Quot.mk _ (baseRaw n s)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun s => Quot.sound fun Y f => by
    rw [evr_map, evr_base, evr_base]
    exact (nat_el (Y.base n) θ s).symm

/-- `γ` acting on a generating simplex. -/
def Raw.act {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (t : Raw A n k) :
    Raw A n k :=
  ⟨t.p, t.q, t.h, γ * t.γ, t.a, t.v⟩

/-- `evr f` is equivariant. -/
theorem evr_act {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (t : Raw A n k) :
    evr f (t.act γ) = (Y.act n γ).hom.app k (evr f t) :=
  act_mul_apply _ _ _ _ _ _

/-- `γ` acting on level `n`. -/
def actMap (n : ℕ) (γ : Equiv.Perm (Fin n)) : fLevel A n ⟶ fLevel A n where
  app k := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.act γ)) fun s t h =>
    Quot.sound fun Y f => by rw [evr_act, evr_act, h Y f])
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => rfl

/-- `actMap` is multiplicative. -/
theorem actMap_mul (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    actMap (A := A) n δ ≫ actMap n γ = actMap n (γ * δ) :=
  fLevel_hom_ext fun k t => by
    change Quot.mk _ (⟨t.p, t.q, t.h, γ * (δ * t.γ), t.a, t.v⟩ : Raw A n k) =
      Quot.mk _ ⟨t.p, t.q, t.h, γ * δ * t.γ, t.a, t.v⟩
    rw [mul_assoc]

/-- `actMap` is unital. -/
theorem actMap_one (n : ℕ) : actMap (A := A) n 1 = 𝟙 _ :=
  fLevel_hom_ext fun k t => by
    change Quot.mk _ (⟨t.p, t.q, t.h, 1 * t.γ, t.a, t.v⟩ : Raw A n k) = Quot.mk _ t
    rw [one_mul]

/-- The `Σₙ`-action on level `n`. -/
def actHom (n : ℕ) : Equiv.Perm (Fin n) →* Aut (fLevel A n) where
  toFun γ := ⟨actMap n γ, actMap n γ⁻¹, by rw [actMap_mul, inv_mul_cancel, actMap_one],
    by rw [actMap_mul, mul_inv_cancel, actMap_one]⟩
  map_one' := Iso.ext (actMap_one n)
  map_mul' γ δ := Iso.ext (actMap_mul n γ δ).symm

/-- `evQ f` is equivariant. -/
theorem evQ_act {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (x : (fLevel A n).obj k) :
    evQ f ((actHom n γ).hom.app k x) = (Y.act n γ).hom.app k (evQ f x) := by
  induction x using Quot.ind with | mk t => exact evr_act f γ t

/-- The structure map on a generating simplex, `σ(γ · σ^q(a, v), s) =
(γ + 1) · σ^{q+1}(a, v, s)`. -/
def Raw.shift {n : ℕ} {k : SimplexCategoryᵒᵖ} (t : Raw A n k) (s : (Δ[1] : SSet.{u}).obj k) :
    Raw A (n + 1) k :=
  ⟨t.p, t.q + 1, by have := t.h; omega, Equiv.Perm.blockSum n 1 (t.γ, 1), t.a,
    Fin.snoc (α := fun _ => _) t.v s⟩

/-- `evr f` commutes with the structure maps. -/
theorem evr_shift {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (t : Raw A n k) (s : (Δ[1] : SSet.{u}).obj k) :
    evr f (t.shift s) = (Y.σ n).app k ⟨evr f t, s⟩ := by
  obtain ⟨p, q, rfl, γ, a, v⟩ := t
  have e := Y.equivariant (p + q) 1 γ 1 k
    (iterStructureMap Y.σ p k q ((f.app ⟨p⟩).right.app k a) v) fun _ => s
  refine Eq.trans ?_ e.symm
  change (Y.act _ _).hom.app k ((Y.σ (p + q)).app k ⟨iterStructureMap Y.σ p k q _
    (Fin.init (Fin.snoc (α := fun _ => _) v s)), Fin.snoc (α := fun _ => _) v s (Fin.last q)⟩) =
      (Y.act _ _).hom.app k ((Y.σ (p + q)).app k ⟨iterStructureMap Y.σ p k q _ v, s⟩)
  rw [Fin.init_snoc, Fin.snoc_last]
  rfl

/-- The structure maps of the free spectrum. -/
def σF (n : ℕ) : fLevel A n ⊗ Δ[1] ⟶ fLevel A (n + 1) where
  app k := TypeCat.ofHom fun xs => Quot.lift (fun t => Quot.mk _ (t.shift xs.2))
    (fun s t h => Quot.sound fun Y f => by rw [evr_shift, evr_shift, h Y f]) xs.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => by
    induction x using Quot.ind with | mk t =>
    refine Quot.sound fun Y f => ?_
    change evr f ((t.map θ).shift _) = evr f ((t.shift s).map θ)
    rw [evr_shift, evr_map, evr_map, evr_shift]
    exact (nat_el (Y.σ n) θ (evr f t, s)).symm

/-- `evQ f` commutes with the structure maps. -/
theorem evQ_σ {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (x : (fLevel A n).obj k) (s : (Δ[1] : SSet.{u}).obj k) :
    evQ f ((σF n).app k ⟨x, s⟩) = (Y.σ n).app k ⟨evQ f x, s⟩ := by
  induction x using Quot.ind with | mk t => exact evr_shift f t s

/-- `evQ f` commutes with the iterated structure maps. -/
theorem evQ_iter {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) : ∀ (m : ℕ) (x : (fLevel A n).obj k)
    (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    evQ f (iterStructureMap σF n k m x v) = iterStructureMap Y.σ n k m (evQ f x) v := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro x v
    refine (evQ_σ f _ _).trans ?_
    exact congrArg (fun y => (Y.σ (n + m)).app k ⟨y, v (Fin.last m)⟩) (ih x (Fin.init v))

variable (A) in
/-- The free symmetric spectrum `S ⊗ A` on a symmetric sequence `A`: level `n` is generated by
the simplices `γ · σ^q(a, v)` (`a ∈ Aₚ`, `v ∈ Δ[1]^q`, `p + q = n`, `γ ∈ Σₙ`), two generators
being identified when every map `A → U Y` into a symmetric spectrum sends them to the same
simplex. -/
def freeSp : SSet.SymmetricSpectrum.{u} where
  X := fLevel A
  base := baseF
  act := actHom
  act_base n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s =>
    level_ext _ _ fun Y f => by
      change evr f ((baseRaw n s).act γ) = evr f (baseRaw n s)
      rw [evr_act, evr_base]
      exact el (Y.act_base n γ) k s)
  σ := σF
  σ_base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ =>
    level_ext _ _ fun Y f => by
      change evr f ((baseRaw n s).shift t) = evr f (baseRaw (n + 1) _)
      rw [evr_shift, evr_base, evr_base]
      exact el (Y.σ_base n) k ⟨s, t⟩)
  σ_boundary n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ =>
    level_ext _ _ fun Y f => by
      refine (evQ_σ f x _).trans ?_
      refine (el (Y.σ_boundary n) k ⟨evQ f x, b⟩).trans ?_
      exact (evr_base f (n + 1) _).symm)
  equivariant n m γ τ k x w := level_ext _ _ fun Y f => by
    rw [evQ_iter, evQ_act, evQ_act, evQ_iter]
    exact Y.equivariant n m γ τ k (evQ f x) w

/-- The generator `σ⁰(a)` for `a ∈ Aₙ`. -/
def unitRaw (n : ℕ) {k : SimplexCategoryᵒᵖ} (a : (A.obj ⟨n⟩).right.obj k) : Raw A n k :=
  ⟨n, 0, rfl, 1, a, Fin.elim0⟩

/-- `evr f` on `σ⁰(a)` is `f a`. -/
theorem evr_unit {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) (n : ℕ)
    {k : SimplexCategoryᵒᵖ} (a : (A.obj ⟨n⟩).right.obj k) :
    evr f (unitRaw n a) = (f.app ⟨n⟩).right.app k a :=
  act_one_apply Y n k _

/-- `evQ f` commutes with the `Σₙ`-actions of the underlying sequences. -/
theorem evQ_seq {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) {n : ℕ}
    (e : (⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩) {k : SimplexCategoryᵒᵖ} (x : (fLevel A n).obj k) :
    evQ f (((toSymmetricSequence.obj (freeSp A)).map e).right.app k x) =
      ((toSymmetricSequence.obj Y).map e).right.app k (evQ f x) := by
  simp only [toSymmetricSequence, Under.homMk_right, eqToHom_refl, Category.comp_id]
  exact evQ_act f _ x

variable (A) in
/-- The unit `A → U(S ⊗ A)`, `a ↦ σ⁰(a)`. -/
def ηF : A ⟶ toSymmetricSequence.obj (freeSp A) where
  app P := Under.homMk
    { app k := TypeCat.ofHom fun a => Quot.mk _ (unitRaw P.len a)
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun a => Quot.sound fun Y f => by
        rw [evr_map, evr_unit, evr_unit]
        exact (nat_el (f.app P).right θ a).symm }
    (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => rfl))
  naturality P P' e := by
    obtain ⟨n⟩ := P
    obtain ⟨n'⟩ := P'
    obtain rfl : n = n' := Fin.equiv_iff_eq.mp ⟨e⟩
    refine Under.UnderMorphism.ext (NatTrans.ext (funext fun k =>
      ConcreteCategory.hom_ext _ _ fun a => level_ext _ _ fun Y f => ?_))
    change evr f (unitRaw n _) = evQ f (((toSymmetricSequence.obj (freeSp A)).map e).right.app k
      (Quot.mk (Rel A n k) (unitRaw n a)))
    refine (evr_unit f n _).trans (Eq.trans ?_ (evQ_seq f e _).symm)
    refine Eq.trans ?_ (congrArg (fun y => ((toSymmetricSequence.obj Y).map e).right.app k y)
      (evr_unit f n a)).symm
    exact el (congrArg Under.Hom.right (f.naturality e)) k a

/-- The map `S ⊗ A → Y` induced by `f : A → U Y`. -/
def descF {Y : SSet.SymmetricSpectrum.{u}} (f : A ⟶ toSymmetricSequence.obj Y) :
    freeSp A ⟶ Y where
  app _ :=
    { app _ := TypeCat.ofHom (evQ f)
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => evQ_map f θ x }
  base n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun s => evr_base f n s)
  act _ γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => evQ_act f γ x)
  σ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => evQ_σ f x s)

/-- Every generator is `γ · σ^q(η a, v)`. -/
theorem decomp {p q : ℕ} {k : SimplexCategoryᵒᵖ} (a : (A.obj ⟨p⟩).right.obj k)
    (γ : Equiv.Perm (Fin (p + q))) (v : Fin q → (Δ[1] : SSet.{u}).obj k) :
    (Quot.mk _ (⟨p, q, rfl, γ, a, v⟩ : Raw A (p + q) k) : (fLevel A (p + q)).obj k) =
      ((freeSp A).act (p + q) γ).hom.app k
        (iterStructureMap (freeSp A).σ p k q (Quot.mk _ (unitRaw p a)) v) :=
  level_ext _ _ fun Y f => by
    refine Eq.trans ?_ (evQ_act f γ _).symm
    refine congrArg (fun y => (Y.act (p + q) γ).hom.app k y) ?_
    refine Eq.trans ?_ (evQ_iter f p k q _ v).symm
    exact congrArg (fun y => iterStructureMap Y.σ p k q y v) (evr_unit f p a).symm

variable (A) in
/-- The bijection `Sp^Σ(S ⊗ A, Y) ≃ S∗^Σ(A, U Y)`, `h ↦ U h ∘ η`. -/
def homEquivF (Y : SSet.SymmetricSpectrum.{u}) :
    (freeSp A ⟶ Y) ≃ (A ⟶ toSymmetricSequence.obj Y) where
  toFun h := ηF A ≫ toSymmetricSequence.map h
  invFun f := descF f
  left_inv h := by
    refine Hom.ext (funext fun n => fLevel_hom_ext fun k t => ?_)
    obtain ⟨p, q, rfl, γ, a, v⟩ := t
    refine Eq.trans ?_ (congrArg (fun x => (Hom.app h (p + q)).app k x) (decomp a γ v)).symm
    refine Eq.trans ?_ (el (Hom.act h (p + q) γ) k _).symm
    exact congrArg (fun y => (Y.act (p + q) γ).hom.app k y) (hom_iter h p k q _ v).symm
  right_inv f := NatTrans.ext (funext fun P => Under.UnderMorphism.ext (NatTrans.ext (funext
    fun k => ConcreteCategory.hom_ext _ _ fun a => evr_unit f P.len a)))

/-- The forgetful functor `Sp^Σ → S∗^Σ` has a left adjoint, the free `S`-module functor. -/
instance isRightAdjoint_toSymmetricSequence : toSymmetricSequence.{u}.IsRightAdjoint :=
  ⟨_, ⟨Adjunction.adjunctionOfEquivLeft (fun A Y => homEquivF A Y)
    (fun _ _ _ _ _ => by simp only [homEquivF, Equiv.coe_fn_mk, Functor.map_comp,
      Category.assoc])⟩⟩

/-- `[− ∧ 1 ∧ −] : K ∧ Sⁿ → (FₘK)ₘ₊ₙ`, `x ∧ t ↦ σⁿ(ηₓ, t)`, for every `K`, `m`, `n`, with `Fₘ`
the free functor of the instance `isRightAdjoint_toSymmetricSequence`. -/
def freeShiftMapOf (K : PointedSSet.{u}) (m n : ℕ) : FreeShiftMap K m n :=
  ⟨freeShiftAdj K m n, freeShiftAdj_apply K m n⟩

end

end FreeSpectrum

/-- `[− ∧ 1 ∧ −] : S¹ ∧ S¹ → (F₁S¹)₂`, `x ∧ t ↦ σ(ηₓ, t)`: `K = S¹ = Ev₁ S`, `m = 1`, `n = 1`
(Schwede, Symmetric spectra, Exercise E.I.40). -/
noncomputable def sphereFreeShiftMap : FreeShiftMap ((ev 1).obj sphereSpectrum.{0}) 1 1 :=
  FreeSpectrum.freeShiftMapOf _ 1 1

namespace HSmash

noncomputable section

variable (X Y : SSet.SymmetricSpectrum.{u})

/-- A generating simplex of level `n` of `X ∧^h Y`: `γ · σʳ(b_{p,q}(x, y), v)` or
`γ · σʳ(H_{p,q}(x, y, t, s), v)`. -/
inductive Raw (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u where
  | b (p q r : ℕ) (h : p + q + r = n) (γ : Equiv.Perm (Fin n)) (x : (X.X p).obj k)
      (y : (Y.X q).obj k) (v : Fin r → (Δ[1] : SSet.{u}).obj k)
  | H (p q r : ℕ) (h : p + q + 1 + r = n) (γ : Equiv.Perm (Fin n)) (x : (X.X p).obj k)
      (y : (Y.X q).obj k) (t s : (Δ[1] : SSet.{u}).obj k) (v : Fin r → (Δ[1] : SSet.{u}).obj k)

variable {X Y}

/-- The value of a generating simplex under a homotopy bimorphism `c`. -/
def evr {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (t : Raw X Y n k) : (Z.X n).obj k := match t with
  | .b p q r h γ x y v => (Z.act n γ).hom.app k (FreeSpectrum.castX Z h
      (iterStructureMap Z.σ (p + q) k r ((c.b p q (p + q) rfl).app k ⟨x, y⟩) v))
  | .H p q r h γ x y t s v => (Z.act n γ).hom.app k (FreeSpectrum.castX Z h
      (iterStructureMap Z.σ (p + q + 1) k r ((c.H p q).app k ⟨⟨⟨x, y⟩, t⟩, s⟩) v))

variable (X Y) in
/-- Two generating simplices are identified when every homotopy bimorphism agrees on
them. -/
def Rel (n : ℕ) (k : SimplexCategoryᵒᵖ) (s t : Raw X Y n k) : Prop :=
  ∀ (Z : SSet.SymmetricSpectrum.{u}) (c : HomotopyBimorphism X Y Z), evr c s = evr c t

/-- The simplicial operators on generating simplices. -/
def Raw.map {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw X Y n k) :
    Raw X Y n k' := match t with
  | .b p q r h γ x y v => .b p q r h γ ((X.X p).map θ x) ((Y.X q).map θ y)
      fun i => (Δ[1] : SSet.{u}).map θ (v i)
  | .H p q r h γ x y t s v => .H p q r h γ ((X.X p).map θ x) ((Y.X q).map θ y)
      ((Δ[1] : SSet.{u}).map θ t) ((Δ[1] : SSet.{u}).map θ s)
      fun i => (Δ[1] : SSet.{u}).map θ (v i)

/-- `evr c` commutes with the simplicial operators. -/
theorem evr_map {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw X Y n k) :
    evr c (t.map θ) = (Z.X n).map θ (evr c t) := by
  rcases t with ⟨p, q, r, rfl, γ, x, y, v⟩ | ⟨p, q, r, rfl, γ, x, y, t, s, v⟩
  · refine Eq.trans ?_ (FreeSpectrum.nat_el (Z.act _ γ).hom θ _).symm
    refine congrArg (fun z => (Z.act _ γ).hom.app k' z) ?_
    refine Eq.trans ?_ (FreeSpectrum.iter_map Z θ (p + q) r _ v).symm
    exact congrArg (fun z => iterStructureMap Z.σ (p + q) k' r z _)
      (FreeSpectrum.nat_el (c.b p q (p + q) rfl) θ ⟨x, y⟩).symm
  · refine Eq.trans ?_ (FreeSpectrum.nat_el (Z.act _ γ).hom θ _).symm
    refine congrArg (fun z => (Z.act _ γ).hom.app k' z) ?_
    refine Eq.trans ?_ (FreeSpectrum.iter_map Z θ (p + q + 1) r _ v).symm
    exact congrArg (fun z => iterStructureMap Z.σ (p + q + 1) k' r z _)
      (FreeSpectrum.nat_el (c.H p q) θ ⟨⟨⟨x, y⟩, t⟩, s⟩).symm

variable (X Y) in
/-- Level `n` of `X ∧^h Y`. -/
def level (n : ℕ) : SSet.{u} where
  obj k := Quot (Rel X Y n k)
  map θ := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.map θ)) fun s t hst =>
    Quot.sound fun Z c => by rw [evr_map, evr_map, hst Z c])
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact (Quot.sound (r := Rel X Y n k) (a := t.map (𝟙 k)) (b := t) fun Z c => by
      rw [evr_map, FreeSpectrum.map_id_el])
  map_comp {k k' k''} θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact (Quot.sound (r := Rel X Y n k'') (a := t.map (θ ≫ θ')) (b := (t.map θ).map θ')
      fun Z c => by rw [evr_map, evr_map, evr_map, FreeSpectrum.map_comp_el])

/-- Maps out of a level of `X ∧^h Y` are determined on generators. -/
theorem level_hom_ext {n : ℕ} {W : SSet.{u}} {f g : level X Y n ⟶ W}
    (h : ∀ k (t : Raw X Y n k), f.app k (Quot.mk _ t) = g.app k (Quot.mk _ t)) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => exact h k t)

/-- The map `X ∧^h Y → Z` induced by `c`, on simplices. -/
def evQ {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (x : (level X Y n).obj k) : (Z.X n).obj k :=
  Quot.lift (evr c) (fun _ _ h => h Z c) x

/-- Two simplices of `X ∧^h Y` agreeing under every homotopy bimorphism are equal. -/
theorem level_ext {n : ℕ} {k : SimplexCategoryᵒᵖ} (x y : (level X Y n).obj k)
    (h : ∀ (Z : SSet.SymmetricSpectrum.{u}) (c : HomotopyBimorphism X Y Z),
      evQ c x = evQ c y) : x = y := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound h

/-- `evQ c` commutes with the simplicial operators. -/
theorem evQ_map {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x : (level X Y n).obj k) :
    evQ c ((level X Y n).map θ x) = (Z.X n).map θ (evQ c x) := by
  induction x using Quot.ind with | mk t => exact evr_map c θ t

/-- The basepoint `b_{n,0}(∗, ∗)` of level `n`. -/
def baseRaw (n : ℕ) {k : SimplexCategoryᵒᵖ} (s : (𝟙_ SSet.{u}).obj k) : Raw X Y n k :=
  .b n 0 0 rfl 1 ((X.base n).app k s) ((Y.base 0).app k s) Fin.elim0

/-- `evr c` sends the basepoint to the basepoint. -/
theorem evr_base {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) (n : ℕ)
    {k : SimplexCategoryᵒᵖ} (s : (𝟙_ SSet.{u}).obj k) :
    evr c (baseRaw (X := X) (Y := Y) n s) = (Z.base n).app k s := by
  refine (FreeSpectrum.act_one_apply Z n k _).trans ?_
  refine (FreeSpectrum.el (c.base_left n 0 n rfl) k ⟨s, (Y.base 0).app k s⟩).trans ?_
  exact congrArg ((Z.base n).app k) (Subsingleton.elim _ _)

/-- The basepoint of level `n`, as a map. -/
def baseF (n : ℕ) : 𝟙_ SSet.{u} ⟶ level X Y n where
  app k := TypeCat.ofHom fun s => Quot.mk _ (baseRaw n s)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun s => Quot.sound fun Z c => by
    rw [evr_map, evr_base, evr_base]
    exact (FreeSpectrum.nat_el (Z.base n) θ s).symm

/-- `γ` acting on a generating simplex. -/
def Raw.act {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ' : Equiv.Perm (Fin n)) (t : Raw X Y n k) :
    Raw X Y n k := match t with
  | .b p q r h γ x y v => .b p q r h (γ' * γ) x y v
  | .H p q r h γ x y t s v => .H p q r h (γ' * γ) x y t s v

/-- `evr c` is equivariant. -/
theorem evr_act {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (t : Raw X Y n k) :
    evr c (t.act γ) = (Z.act n γ).hom.app k (evr c t) := by
  cases t <;> exact FreeSpectrum.act_mul_apply _ _ _ _ _ _

/-- `γ` acting on level `n`. -/
def actMap (n : ℕ) (γ : Equiv.Perm (Fin n)) : level X Y n ⟶ level X Y n where
  app k := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.act γ)) fun s t h =>
    Quot.sound fun Z c => by rw [evr_act, evr_act, h Z c])
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => cases t <;> rfl

/-- `actMap` is multiplicative. -/
theorem actMap_mul (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    actMap (X := X) (Y := Y) n δ ≫ actMap n γ = actMap n (γ * δ) :=
  level_hom_ext fun k t => by
    cases t with
    | b p q r h ε x y v =>
      change Quot.mk _ (Raw.b p q r h (γ * (δ * ε)) x y v : Raw X Y n k) =
        Quot.mk _ (Raw.b p q r h (γ * δ * ε) x y v)
      rw [mul_assoc]
    | H p q r h ε x y t s v =>
      change Quot.mk _ (Raw.H p q r h (γ * (δ * ε)) x y t s v : Raw X Y n k) =
        Quot.mk _ (Raw.H p q r h (γ * δ * ε) x y t s v)
      rw [mul_assoc]

/-- `actMap` is unital. -/
theorem actMap_one (n : ℕ) : actMap (X := X) (Y := Y) n 1 = 𝟙 _ :=
  level_hom_ext fun k t => by
    cases t with
    | b p q r h ε x y v =>
      change Quot.mk _ (Raw.b p q r h (1 * ε) x y v : Raw X Y n k) =
        Quot.mk _ (Raw.b p q r h ε x y v)
      rw [one_mul]
    | H p q r h ε x y t s v =>
      change Quot.mk _ (Raw.H p q r h (1 * ε) x y t s v : Raw X Y n k) =
        Quot.mk _ (Raw.H p q r h ε x y t s v)
      rw [one_mul]

/-- The `Σₙ`-action on level `n`. -/
def actHom (n : ℕ) : Equiv.Perm (Fin n) →* Aut (level X Y n) where
  toFun γ := ⟨actMap n γ, actMap n γ⁻¹, by rw [actMap_mul, inv_mul_cancel, actMap_one],
    by rw [actMap_mul, mul_inv_cancel, actMap_one]⟩
  map_one' := Iso.ext (actMap_one n)
  map_mul' γ δ := Iso.ext (actMap_mul n γ δ).symm

/-- `evQ c` is equivariant. -/
theorem evQ_act {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (x : (level X Y n).obj k) :
    evQ c ((actHom n γ).hom.app k x) = (Z.act n γ).hom.app k (evQ c x) := by
  induction x using Quot.ind with | mk t => exact evr_act c γ t

/-- One more structure map after `γ · σʳ`: `(γ + 1) · σʳ⁺¹(z, v, s) = σ(γ · σʳ(z, v), s)`
in any symmetric spectrum. -/
theorem iter_snoc_act (Z : SSet.SymmetricSpectrum.{u}) (m r : ℕ) (k : SimplexCategoryᵒᵖ)
    (γ : Equiv.Perm (Fin (m + r))) (z : (Z.X m).obj k) (v : Fin r → (Δ[1] : SSet.{u}).obj k)
    (s : (Δ[1] : SSet.{u}).obj k) :
    (Z.act (m + r + 1) (Equiv.Perm.blockSum (m + r) 1 (γ, 1))).hom.app k
      (iterStructureMap Z.σ m k (r + 1) z (Fin.snoc (α := fun _ => _) v s)) =
    (Z.σ (m + r)).app k ⟨(Z.act (m + r) γ).hom.app k (iterStructureMap Z.σ m k r z v), s⟩ := by
  have e := Z.equivariant (m + r) 1 γ 1 k (iterStructureMap Z.σ m k r z v) fun _ => s
  refine Eq.trans ?_ e.symm
  change (Z.act _ _).hom.app k ((Z.σ (m + r)).app k ⟨iterStructureMap Z.σ m k r z
    (Fin.init (Fin.snoc (α := fun _ => _) v s)), Fin.snoc (α := fun _ => _) v s (Fin.last r)⟩) =
      (Z.act _ _).hom.app k ((Z.σ (m + r)).app k ⟨iterStructureMap Z.σ m k r z v, s⟩)
  rw [Fin.init_snoc, Fin.snoc_last]

/-- The structure map on a generating simplex, `σ(γ · σʳ(g, v), s) =
(γ + 1) · σʳ⁺¹(g, v, s)`. -/
def Raw.shift {n : ℕ} {k : SimplexCategoryᵒᵖ} (s' : (Δ[1] : SSet.{u}).obj k)
    (t : Raw X Y n k) : Raw X Y (n + 1) k := match t with
  | .b p q r h γ x y v => .b p q (r + 1) (by omega) (Equiv.Perm.blockSum n 1 (γ, 1)) x y
      (Fin.snoc (α := fun _ => _) v s')
  | .H p q r h γ x y t s v => .H p q (r + 1) (by omega) (Equiv.Perm.blockSum n 1 (γ, 1)) x y t s
      (Fin.snoc (α := fun _ => _) v s')

/-- `evr c` commutes with the structure maps. -/
theorem evr_shift {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (t : Raw X Y n k) (s' : (Δ[1] : SSet.{u}).obj k) :
    evr c (t.shift s') = (Z.σ n).app k ⟨evr c t, s'⟩ := by
  rcases t with ⟨p, q, r, rfl, γ, x, y, v⟩ | ⟨p, q, r, rfl, γ, x, y, t, s, v⟩
  · exact iter_snoc_act Z (p + q) r k γ _ v s'
  · exact iter_snoc_act Z (p + q + 1) r k γ _ v s'

/-- The structure maps of `X ∧^h Y`. -/
def σF (n : ℕ) : level X Y n ⊗ Δ[1] ⟶ level X Y (n + 1) where
  app k := TypeCat.ofHom fun xs => Quot.lift (fun t => Quot.mk _ (t.shift xs.2))
    (fun s t h => Quot.sound fun Z c => by rw [evr_shift, evr_shift, h Z c]) xs.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => by
    induction x using Quot.ind with | mk t =>
    refine Quot.sound fun Z c => ?_
    change evr c ((t.map θ).shift _) = evr c ((t.shift s).map θ)
    rw [evr_shift, evr_map, evr_map, evr_shift]
    exact (FreeSpectrum.nat_el (Z.σ n) θ (evr c t, s)).symm

/-- `evQ c` commutes with the structure maps. -/
theorem evQ_σ {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (x : (level X Y n).obj k) (s : (Δ[1] : SSet.{u}).obj k) :
    evQ c ((σF n).app k ⟨x, s⟩) = (Z.σ n).app k ⟨evQ c x, s⟩ := by
  induction x using Quot.ind with | mk t => exact evr_shift c t s

/-- `evQ c` commutes with the iterated structure maps. -/
theorem evQ_iter {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) : ∀ (m : ℕ) (x : (level X Y n).obj k)
    (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    evQ c (iterStructureMap σF n k m x v) = iterStructureMap Z.σ n k m (evQ c x) v := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro x v
    refine (evQ_σ c _ _).trans ?_
    exact congrArg (fun y => (Z.σ (n + m)).app k ⟨y, v (Fin.last m)⟩) (ih x (Fin.init v))

variable (X Y) in
/-- The spectrum `X ∧^h Y`: level `n` is generated by the simplices `γ · σʳ(b_{p,q}(x, y), v)`
and `γ · σʳ(H_{p,q}(x, y, t, s), v)`, two generators being identified when every homotopy
bimorphism `(X, Y) → Z` sends them to the same simplex. -/
def hsp : SSet.SymmetricSpectrum.{u} where
  X := level X Y
  base := baseF
  act := actHom
  act_base n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s =>
    level_ext _ _ fun Z c => by
      change evr c ((baseRaw n s).act γ) = evr c (baseRaw n s)
      rw [evr_act, evr_base]
      exact FreeSpectrum.el (Z.act_base n γ) k s)
  σ := σF
  σ_base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ =>
    level_ext _ _ fun Z c => by
      change evr c ((baseRaw n s).shift t) = evr c (baseRaw (n + 1) _)
      rw [evr_shift, evr_base, evr_base]
      exact FreeSpectrum.el (Z.σ_base n) k ⟨s, t⟩)
  σ_boundary n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ =>
    level_ext _ _ fun Z c => by
      refine (evQ_σ c x _).trans ?_
      refine (FreeSpectrum.el (Z.σ_boundary n) k ⟨evQ c x, b⟩).trans ?_
      exact (evr_base c (n + 1) _).symm)
  equivariant n m γ τ k x w := level_ext _ _ fun Z c => by
    rw [evQ_iter, evQ_act, evQ_act, evQ_iter]
    exact Z.equivariant n m γ τ k (evQ c x) w

/-- The map `X ∧^h Y → Z` induced by a homotopy bimorphism `c : (X, Y) → Z`. -/
def desc {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) : hsp X Y ⟶ Z where
  app _ :=
    { app _ := TypeCat.ofHom (evQ c)
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => evQ_map c θ x }
  base n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun s => evr_base c n s)
  act _ γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => evQ_act c γ x)
  σ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => evQ_σ c x s)

/-- The components `b_{p,q} : Xₚ × Y_q → (X ∧^h Y)ₙ` of the universal homotopy
bimorphism, `(x, y) ↦ b_{p,q}(x, y)`. -/
def ιb (p q n : ℕ) (h : p + q = n) : X.X p ⊗ Y.X q ⟶ (hsp X Y).X n where
  app k := TypeCat.ofHom fun xy => Quot.mk _ (.b p q 0 h 1 xy.1 xy.2 Fin.elim0)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => by
    change Quot.mk _ (Raw.b p q 0 h 1 _ _ _ : Raw X Y n k') = Quot.mk _ (Raw.b p q 0 h 1 _ _ _)
    congr 2
    exact funext fun i => i.elim0

/-- The homotopies `H_{p,q}` of the universal homotopy bimorphism,
`((x, y), t), s) ↦ H_{p,q}(x, y, t, s)`. -/
def ιH (p q : ℕ) : ((X.X p ⊗ Y.X q) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (hsp X Y).X (p + q + 1) where
  app k := TypeCat.ofHom fun xyts => Quot.mk _
    (.H p q 0 rfl 1 xyts.1.1.1 xyts.1.1.2 xyts.1.2 xyts.2 Fin.elim0)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, y⟩, t⟩, s⟩ => by
    change Quot.mk _ (Raw.H p q 0 rfl 1 _ _ _ _ _ : Raw X Y (p + q + 1) k') =
      Quot.mk _ (Raw.H p q 0 rfl 1 _ _ _ _ _)
    congr 2
    exact funext fun i => i.elim0

/-- `b_{p,q}` followed by the induced map is `c.b_{p,q}`. -/
theorem ιb_desc {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) (p q n : ℕ)
    (h : p + q = n) : ιb p q n h ≫ Hom.app (desc c) n = c.b p q n h := by
  subst h
  exact NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ =>
    FreeSpectrum.act_one_apply Z _ k _)

/-- `H_{p,q}` followed by the induced map is `c.H_{p,q}`. -/
theorem ιH_desc {Z : SSet.SymmetricSpectrum.{u}} (c : HomotopyBimorphism X Y Z) (p q : ℕ) :
    ιH p q ≫ Hom.app (desc c) (p + q + 1) = c.H p q :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
    FreeSpectrum.act_one_apply Z _ k _)

/-- Maps into a level of `X ∧^h Y` agreeing after every induced map are equal. -/
theorem hom_ext_desc {W : SSet.{u}} {n : ℕ} {f g : W ⟶ (hsp X Y).X n}
    (h : ∀ (Z : SSet.SymmetricSpectrum.{u}) (c : HomotopyBimorphism X Y Z),
      f ≫ Hom.app (desc c) n = g ≫ Hom.app (desc c) n) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun w =>
    level_ext _ _ fun Z c => FreeSpectrum.el (h Z c) k w)

variable (X Y) in
/-- The universal homotopy bimorphism `ι : (X, Y) → X ∧^h Y`. -/
def ιHB : HomotopyBimorphism X Y (hsp X Y) where
  b := ιb
  base_left p q n h := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιb_desc, Category.assoc, Hom.base]
    exact c.base_left p q n h
  base_right p q n h := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιb_desc, Category.assoc, Hom.base]
    exact c.base_right p q n h
  equivariant p q n h γ τ := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιb_desc, Category.assoc, Hom.act, ← Category.assoc, ιb_desc]
    exact c.equivariant p q n h γ τ
  σ_right p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιb_desc, Category.assoc, Category.assoc, Hom.σ,
      ← comp_whiskerRight_assoc, ιb_desc]
    exact c.σ_right p q
  H := ιH
  H_zero p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc, Category.assoc, Hom.σ, ← comp_whiskerRight_assoc, ιb_desc]
    exact c.H_zero p q
  H_one p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc]
    simp only [Category.assoc]
    rw [Hom.act, reassoc_of% (ιb_desc c)]
    exact c.H_one p q
  H_base_left p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc, Category.assoc, Hom.base]
    exact c.H_base_left p q
  H_base_right p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc, Category.assoc, Hom.base]
    exact c.H_base_right p q
  H_boundary p q := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc, Category.assoc, Hom.base]
    exact c.H_boundary p q
  H_equivariant p q γ τ := hom_ext_desc fun Z c => by
    rw [Category.assoc, ιH_desc, Category.assoc, Hom.act, ← Category.assoc, ιH_desc]
    exact c.H_equivariant p q γ τ
  H_σ p q := hom_ext_desc (n := p + (q + 1) + 1) fun Z c => by
    rw [Category.assoc, ιH_desc]
    simp only [Category.assoc]
    erw [Hom.act]
    rw [reassoc_of% (Hom.σ (desc c) (p + q + 1)), ← comp_whiskerRight_assoc, ιH_desc]
    exact c.H_σ p q

/-- Every `b`-generator is `γ · σʳ(ι.b(x, y), v)`. -/
theorem decomp_b {p q r : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin (p + q + r)))
    (x : (X.X p).obj k) (y : (Y.X q).obj k) (v : Fin r → (Δ[1] : SSet.{u}).obj k) :
    (Quot.mk _ (Raw.b p q r rfl γ x y v) : (level X Y (p + q + r)).obj k) =
      ((hsp X Y).act (p + q + r) γ).hom.app k
        (iterStructureMap (hsp X Y).σ (p + q) k r ((ιb p q (p + q) rfl).app k ⟨x, y⟩) v) :=
  level_ext _ _ fun Z c => by
    refine Eq.trans ?_ (evQ_act c γ _).symm
    refine congrArg (fun z => (Z.act (p + q + r) γ).hom.app k z) ?_
    refine Eq.trans ?_ (evQ_iter c (p + q) k r _ v).symm
    exact congrArg (fun z => iterStructureMap Z.σ (p + q) k r z v)
      (FreeSpectrum.act_one_apply Z _ k _).symm

/-- Every `H`-generator is `γ · σʳ(ι.H(x, y, t, s), v)`. -/
theorem decomp_H {p q r : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin (p + q + 1 + r)))
    (x : (X.X p).obj k) (y : (Y.X q).obj k) (t s : (Δ[1] : SSet.{u}).obj k)
    (v : Fin r → (Δ[1] : SSet.{u}).obj k) :
    (Quot.mk _ (Raw.H p q r rfl γ x y t s v) : (level X Y (p + q + 1 + r)).obj k) =
      ((hsp X Y).act (p + q + 1 + r) γ).hom.app k
        (iterStructureMap (hsp X Y).σ (p + q + 1) k r
          ((ιH p q).app k ⟨⟨⟨x, y⟩, t⟩, s⟩) v) :=
  level_ext _ _ fun Z c => by
    refine Eq.trans ?_ (evQ_act c γ _).symm
    refine congrArg (fun z => (Z.act (p + q + 1 + r) γ).hom.app k z) ?_
    refine Eq.trans ?_ (evQ_iter c (p + q + 1) k r _ v).symm
    exact congrArg (fun z => iterStructureMap Z.σ (p + q + 1) k r z v)
      (FreeSpectrum.act_one_apply Z _ k _).symm

end

end HSmash

/-- The homotopy smash product `X ∧^h Y` of any two symmetric spectra of simplicial sets
(Schwede, Symmetric spectra, Exercise E.I.27): the spectrum `HSmash.hsp X Y` with its universal
homotopy bimorphism; a homotopy bimorphism `c` factors through `HSmash.desc c`. -/
noncomputable def homotopySmashProductOf (X Y : SSet.SymmetricSpectrum.{u}) :
    HomotopySmashProduct X Y where
  obj := HSmash.hsp X Y
  ι := HSmash.ιHB X Y
  desc c := HSmash.desc c
  fac_b c p q n h := HSmash.ιb_desc c p q n h
  fac_H c p q := HSmash.ιH_desc c p q
  hom_ext {Z} f g hb hH := by
    refine Hom.ext (funext fun n => HSmash.level_hom_ext fun k t => ?_)
    rcases t with ⟨p, q, r, rfl, γ, x, y, v⟩ | ⟨p, q, r, rfl, γ, x, y, t, s, v⟩
    · rw [HSmash.decomp_b]
      refine (FreeSpectrum.el (Hom.act f _ γ) k _).trans
        (Eq.trans ?_ (FreeSpectrum.el (Hom.act g _ γ) k _).symm)
      refine congrArg (fun z => (Z.act _ γ).hom.app k z) ?_
      refine (FreeSpectrum.hom_iter f (p + q) k r _ v).trans
        (Eq.trans ?_ (FreeSpectrum.hom_iter g (p + q) k r _ v).symm)
      exact congrArg (fun z => iterStructureMap Z.σ (p + q) k r z v)
        (FreeSpectrum.el (hb p q (p + q) rfl) k ⟨x, y⟩)
    · rw [HSmash.decomp_H]
      refine (FreeSpectrum.el (Hom.act f _ γ) k _).trans
        (Eq.trans ?_ (FreeSpectrum.el (Hom.act g _ γ) k _).symm)
      refine congrArg (fun z => (Z.act _ γ).hom.app k z) ?_
      refine (FreeSpectrum.hom_iter f (p + q + 1) k r _ v).trans
        (Eq.trans ?_ (FreeSpectrum.hom_iter g (p + q + 1) k r _ v).symm)
      exact congrArg (fun z => iterStructureMap Z.σ (p + q + 1) k r z v)
        (FreeSpectrum.el (hH p q) k ⟨⟨⟨x, y⟩, t⟩, s⟩)

/-- The homotopy smash product `S ∧^h S` of the sphere spectrum with itself (Schwede, Symmetric
spectra, Exercise E.I.27, applied to `X = Y = S`): level `n` is generated by the simplices
`γ · σʳ(b_{p,q}(x, y), v)` and `γ · σʳ(H_{p,q}(x, y, t, s), v)` with `x ∈ Sᵖ`, `y ∈ S^q`, with the
universal homotopy bimorphism `ι : (S, S) → S ∧^h S`. -/
noncomputable def sphereHomotopySmash :
    HomotopySmashProduct sphereSpectrum.{0} sphereSpectrum.{0} :=
  homotopySmashProductOf _ _

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
