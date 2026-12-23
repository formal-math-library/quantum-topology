import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic


open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet.SymmetricSpectrum

def truncIter {k : ℕ} {X : Fin (k + 1) → SSet.{u}}
    (σ : ∀ n (h : n + 1 ≤ k), X ⟨n, by omega⟩ ⊗ Δ[1] ⟶ X ⟨n + 1, by omega⟩) (n : ℕ)
    (j : SimplexCategoryᵒᵖ) : ∀ m (h : n + m ≤ k), (X ⟨n, by omega⟩).obj j →
      (Fin m → (Δ[1] : SSet.{u}).obj j) → (X ⟨n + m, by omega⟩).obj j := fun m h x v =>
  match m, h, x, v with
  | 0, _, x, _ => x
  | m + 1, h, x, v =>
    (σ (n + m) h).app j ⟨truncIter σ n j m (by omega) x (Fin.init v), v (Fin.last m)⟩

structure Truncated (k : ℕ) where
  X : Fin (k + 1) → SSet.{u}
  base : ∀ n, 𝟙_ SSet.{u} ⟶ X n
  act : ∀ n : Fin (k + 1), Equiv.Perm (Fin n) →* Aut (X n)
  act_base : ∀ n γ, base n ≫ (act n γ).hom = base n
  σ : ∀ n (h : n + 1 ≤ k), X ⟨n, by omega⟩ ⊗ Δ[1] ⟶ X ⟨n + 1, by omega⟩
  σ_base : ∀ n (h : n + 1 ≤ k),
    (base ⟨n, by omega⟩ ▷ Δ[1]) ≫ σ n h = toUnit _ ≫ base ⟨n + 1, by omega⟩
  σ_boundary : ∀ n (h : n + 1 ≤ k),
    (X ⟨n, by omega⟩ ◁ (∂Δ[1]).ι) ≫ σ n h = toUnit _ ≫ base ⟨n + 1, by omega⟩
  equivariant : ∀ n m (h : n + m ≤ k) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) j x v,
    truncIter σ n j m h ((act ⟨n, by omega⟩ γ).hom.app j x) (fun i => v (τ.symm i)) =
      (act ⟨n + m, by omega⟩ (Equiv.Perm.blockSum n m (γ, τ))).hom.app j
        (truncIter σ n j m h x v)

@[ext]
structure Truncated.Hom {k : ℕ} (E F : Truncated.{u} k) where
  app : ∀ n, E.X n ⟶ F.X n
  base : ∀ n, E.base n ≫ app n = F.base n
  act : ∀ n γ, (E.act n γ).hom ≫ app n = app n ≫ (F.act n γ).hom
  σ : ∀ n (h : n + 1 ≤ k), E.σ n h ≫ app ⟨n + 1, by omega⟩ = (app ⟨n, by omega⟩ ▷ Δ[1]) ≫ F.σ n h

instance Truncated.instCategory (k : ℕ) : Category (Truncated.{u} k) where
  Hom := Truncated.Hom
  id E :=
    { app := fun _ => 𝟙 _
      base := fun _ => Category.comp_id _
      act := fun _ _ => by rw [Category.comp_id, Category.id_comp]
      σ := fun _ _ => by rw [Category.comp_id, id_whiskerRight, Category.id_comp] }
  comp f g :=
    { app := fun n => f.app n ≫ g.app n
      base := fun n => by rw [← Category.assoc, f.base, g.base]
      act := fun n γ => by rw [← Category.assoc, f.act, Category.assoc, g.act, Category.assoc]
      σ := fun n h => by
        rw [← Category.assoc, f.σ, Category.assoc, g.σ, ← Category.assoc, comp_whiskerRight] }

def truncation (k : ℕ) : SSet.SymmetricSpectrum.{u} ⥤ Truncated.{u} k where
  obj X :=
    { X := fun n => X.X n
      base := fun n => X.base n
      act := fun n => X.act n
      act_base := fun n => X.act_base n
      σ := fun n _ => X.σ n
      σ_base := fun n _ => X.σ_base n
      σ_boundary := fun n _ => X.σ_boundary n
      equivariant := fun n m h γ τ j x v => by
        have e : ∀ m (h : n + m ≤ k) x v, truncIter (X := fun i => X.X i) (fun i _ => X.σ i)
            n j m h x v = iterStructureMap X.σ n j m x v := by
          intro m
          induction m with
          | zero => intro _ _ _; rfl
          | succ m ih =>
            intro h x v
            exact congrArg (fun y => (X.σ (n + m)).app j ⟨y, v (Fin.last m)⟩)
              (ih (by omega) x (Fin.init v))
        exact (e m h _ _).trans ((X.equivariant n m γ τ j x v).trans (congrArg
          ((X.act (n + m) (Equiv.Perm.blockSum n m (γ, τ))).hom.app j) (e m h x v).symm)) }
  map f := { app := fun n => f.app n, base := fun n => f.base n, act := fun n γ => f.act n γ,
             σ := fun n _ => f.σ n }
  map_id _ := rfl
  map_comp _ _ := rfl

def piLevel (ι : Type) (Y : ι → SSet.{u}) : SSet.{u} where
  obj j := ∀ i, (Y i).obj j
  map θ := TypeCat.ofHom fun y i => (Y i).map θ (y i)
  map_id j := ConcreteCategory.hom_ext _ _ fun y => funext fun i => by
    simp only [CategoryTheory.Functor.map_id, id_apply, TypeCat.ofHom_apply]
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun y => funext fun i => by
    simp only [Functor.map_comp, comp_apply, TypeCat.ofHom_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk]

def piLevelMap {ι : Type} {Y Y' : ι → SSet.{u}} (f : ∀ i, Y i ⟶ Y' i) :
    piLevel ι Y ⟶ piLevel ι Y' where
  app j := TypeCat.ofHom fun y i => (f i).app j (y i)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun y => funext fun i =>
    NatTrans.naturality_apply (f i) θ (y i)

abbrev rightExtensionLevel {k : ℕ} (X : Truncated.{u} k) (n : ℕ) : SSet.{u} :=
  piLevel (PLift (n ≤ k)) fun h => X.X ⟨n, Nat.lt_succ_of_le h.down⟩

def rightExtensionσ {k : ℕ} (X : Truncated.{u} k) (n : ℕ) :
    rightExtensionLevel X n ⊗ Δ[1] ⟶ rightExtensionLevel X (n + 1) where
  app j := TypeCat.ofHom fun yt h =>
    (X.σ n h.down).app j ⟨yt.1 ⟨Nat.le_of_succ_le h.down⟩, yt.2⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => funext fun h =>
    NatTrans.naturality_apply (X.σ n h.down) θ
      ⟨y ⟨Nat.le_of_succ_le h.down⟩, t⟩

def rightExtensionAct {k : ℕ} (X : Truncated.{u} k) (n : ℕ) :
    Equiv.Perm (Fin n) →* Aut (rightExtensionLevel X n) where
  toFun γ :=
    { hom := piLevelMap fun h => (X.act ⟨n, Nat.lt_succ_of_le h.down⟩ γ).hom
      inv := piLevelMap fun h => (X.act ⟨n, Nat.lt_succ_of_le h.down⟩ γ).inv
      hom_inv_id := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun y => funext
        fun h => ConcreteCategory.congr_hom (NatTrans.congr_app
          (X.act ⟨n, Nat.lt_succ_of_le h.down⟩ γ).hom_inv_id j) (y h))
      inv_hom_id := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun y => funext
        fun h => ConcreteCategory.congr_hom (NatTrans.congr_app
          (X.act ⟨n, Nat.lt_succ_of_le h.down⟩ γ).inv_hom_id j) (y h)) }
  map_one' := Iso.ext (NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun y => funext
    fun h => ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Iso.hom (map_one (X.act ⟨n, Nat.lt_succ_of_le h.down⟩))) j) (y h)))
  map_mul' γ δ := Iso.ext (NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun y =>
    funext fun h => ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Iso.hom (map_mul (X.act ⟨n, Nat.lt_succ_of_le h.down⟩) γ δ)) j) (y h)))

def rightExtensionObj {k : ℕ} (X : Truncated.{u} k) : SSet.SymmetricSpectrum.{u} where
  X := rightExtensionLevel X
  base n :=
    { app j := TypeCat.ofHom fun z h => (X.base ⟨n, Nat.lt_succ_of_le h.down⟩).app j z
      naturality j j' θ := ConcreteCategory.hom_ext _ _ fun z => funext fun h =>
        NatTrans.naturality_apply (X.base ⟨n, Nat.lt_succ_of_le h.down⟩) θ z }
  act := rightExtensionAct X
  act_base n γ := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun z => funext
    fun h => ConcreteCategory.congr_hom (NatTrans.congr_app
      (X.act_base ⟨n, Nat.lt_succ_of_le h.down⟩ γ) j) z)
  σ := rightExtensionσ X
  σ_base n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ => funext
    fun h => ConcreteCategory.congr_hom
      (NatTrans.congr_app (X.σ_base n h.down) j) ⟨z, t⟩)
  σ_boundary n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => funext
    fun h => ConcreteCategory.congr_hom
      (NatTrans.congr_app (X.σ_boundary n h.down) j)
        ⟨y ⟨Nat.le_of_succ_le h.down⟩, t⟩)
  equivariant n m γ τ j y v := by
    have e : ∀ m (y : (rightExtensionLevel X n).obj j) v,
        iterStructureMap (rightExtensionσ X) n j m y v =
          fun h : PLift (n + m ≤ k) => truncIter X.σ n j m h.down
            (y ⟨by have := h.down; omega⟩) v := by
      intro m
      induction m with
      | zero => intro y v; rfl
      | succ m ih =>
        intro y v
        exact funext fun h => congrArg
          (fun z => (X.σ (n + m) h.down).app j ⟨z, v (Fin.last m)⟩)
          (congrFun (ih y (Fin.init v)) ⟨by have := h.down; omega⟩)
    have mid : (fun h : PLift (n + m ≤ k) => truncIter X.σ n j m h.down
        ((X.act ⟨n, by have := h.down; omega⟩ γ).hom.app j (y ⟨by have := h.down; omega⟩))
          fun i => v (τ.symm i)) =
        fun h => (X.act ⟨n + m, by have := h.down; omega⟩
          (Equiv.Perm.blockSum n m (γ, τ))).hom.app j (truncIter X.σ n j m
            h.down (y ⟨by have := h.down; omega⟩) v) :=
      funext fun h => X.equivariant n m h.down γ τ j _ v
    exact (e m _ _).trans (mid.trans (congrArg (fun w => (rightExtensionAct X (n + m)
      (Equiv.Perm.blockSum n m (γ, τ))).hom.app j w) (e m y v)).symm)

def rightExtension (k : ℕ) : Truncated.{u} k ⥤ SSet.SymmetricSpectrum.{u} where
  obj := rightExtensionObj
  map f :=
    { app := fun n => piLevelMap fun h => f.app ⟨n, Nat.lt_succ_of_le h.down⟩
      base := fun n => NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun z => funext
        fun h => ConcreteCategory.congr_hom (NatTrans.congr_app
          (f.base ⟨n, Nat.lt_succ_of_le h.down⟩) j) z)
      act := fun n γ => NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun y => funext
        fun h => ConcreteCategory.congr_hom (NatTrans.congr_app
          (f.act ⟨n, Nat.lt_succ_of_le h.down⟩ γ) j) (y h))
      σ := fun n => NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ =>
        funext fun h => ConcreteCategory.congr_hom
          (NatTrans.congr_app (f.σ n h.down) j)
            ⟨y ⟨Nat.le_of_succ_le h.down⟩, t⟩) }
  map_id _ := rfl
  map_comp _ _ := rfl

def evaluation (m : ℕ) :
    SSet.SymmetricSpectrum.{u} ⥤ Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))) where
  obj X := Under.mk (Y := ⟨X.X m, (Aut.toEnd _).comp (X.act m)⟩)
    ⟨X.base m, fun γ => show 𝟙 _ ≫ _ = _ ≫ (X.act m γ).hom from
      (Category.id_comp _).trans (X.act_base m γ).symm⟩
  map f := Under.homMk ⟨f.app m, f.act m⟩ (Action.Hom.ext (f.base m))
  map_id _ := Under.UnderMorphism.ext (Action.Hom.ext rfl)
  map_comp _ _ := Under.UnderMorphism.ext (Action.Hom.ext rfl)

noncomputable def coSemifree (m : ℕ) [(evaluation.{u} m).IsLeftAdjoint] :
    Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))) ⥤ SSet.SymmetricSpectrum.{u} :=
  (evaluation m).rightAdjoint

def coinducedρ (m : ℕ) (K : SSet.{u}) :
    Equiv.Perm (Fin m) →* End (piLevel (Equiv.Perm (Fin m)) fun _ => K) where
  toFun γ := { app := fun _ => TypeCat.ofHom fun φ δ => φ (δ * γ)
               naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  map_one' := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun φ => funext fun δ =>
    congrArg φ (mul_one δ))
  map_mul' γ γ' := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun φ => funext
    fun δ => congrArg φ (mul_assoc δ γ γ').symm)

def coinduced (m : ℕ) : PointedSSet.{u} ⥤ Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))) where
  obj K := Under.mk (Y := ⟨piLevel (Equiv.Perm (Fin m)) fun _ => K.right, coinducedρ m K.right⟩)
    ⟨{ app := fun j => TypeCat.ofHom fun z _ => K.hom.app j z
       naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun z => funext fun _ =>
         NatTrans.naturality_apply K.hom θ z },
     fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)⟩
  map f := Under.homMk ⟨piLevelMap fun _ => f.right,
      fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)⟩
    (Action.Hom.ext (NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun z => funext
      fun _ => ConcreteCategory.congr_hom (NatTrans.congr_app (Under.w f) j) z)))
  map_id _ := Under.UnderMorphism.ext (Action.Hom.ext rfl)
  map_comp _ _ := Under.UnderMorphism.ext (Action.Hom.ext rfl)

noncomputable def coFree (m : ℕ) [(evaluation.{u} m).IsLeftAdjoint] :
    PointedSSet.{u} ⥤ SSet.SymmetricSpectrum.{u} :=
  coinduced m ⋙ coSemifree m

end SSet.SymmetricSpectrum

namespace SSet

def smashPowBad (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) (n : ℕ) (j : SimplexCategoryᵒᵖ) :
    Set (Option (Fin n → K.obj j)) :=
  {p | p.elim True fun v => ∃ i, v i = k₀.app j PUnit.unit}

def smashPow (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) (n : ℕ) : SSet.{u} where
  obj j := Quotient (Setoid.collapse (smashPowBad K k₀ n j))
  map {j j'} θ := TypeCat.ofHom (Quotient.map (Option.map fun v i => K.map θ (v i)) (by
    have hb : ∀ p ∈ smashPowBad K k₀ n j,
        Option.map (fun v i => K.map θ (v i)) p ∈ smashPowBad K k₀ n j' := by
      rintro (_ | v) hp
      · trivial
      · obtain ⟨i, hi⟩ := hp
        exact (⟨i, (congrArg (fun x => K.map θ x) hi).trans
          (NatTrans.naturality_apply k₀ θ PUnit.unit).symm⟩ :
            ∃ i, K.map θ (v i) = k₀.app j' PUnit.unit)
    rintro p q (rfl | ⟨hp, hq⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb p hp, hb q hq⟩))
  map_id j := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.ind with | _ p => ?_
    cases p <;> simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, CategoryTheory.Functor.map_id,
      id_apply, Option.map_id_fun', Quotient.map_mk, id_eq]
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.ind with | _ p => ?_
    cases p <;> simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Functor.map_comp, comp_apply,
      Quotient.map_mk, Option.map_none, Option.map_some]

def smashPowPerm (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    smashPow K k₀ n ⟶ smashPow K k₀ n where
  app j := TypeCat.ofHom (Quotient.map (Option.map fun v i => v (γ.symm i)) (by
    have hb : ∀ p ∈ smashPowBad K k₀ n j,
        Option.map (fun v i => v (γ.symm i)) p ∈ smashPowBad K k₀ n j := by
      rintro (_ | v) hp
      · trivial
      · obtain ⟨i, hi⟩ := hp
        exact (⟨γ i, (congrArg v (γ.symm_apply_apply i)).trans hi⟩ :
          ∃ i', v (γ.symm i') = k₀.app j PUnit.unit)
    rintro p q (rfl | ⟨hp, hq⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb p hp, hb q hq⟩))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.ind with | _ p => ?_
    cases p <;> rfl

def smashPowMul (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) (n m p : ℕ) (h : n + m = p) :
    smashPow K k₀ n ⊗ smashPow K k₀ m ⟶ smashPow K k₀ p where
  app j := TypeCat.ofHom fun xy => Quotient.map₂
    (Option.map₂ fun v w i => Fin.append v w (Fin.cast h.symm i)) (by
      have hl : ∀ a b, a ∈ smashPowBad K k₀ n j → Option.map₂ (fun v w i =>
          Fin.append v w (Fin.cast h.symm i)) a b ∈ smashPowBad K k₀ p j := by
        rintro (_ | v) (_ | w) ha
        · trivial
        · trivial
        · trivial
        · obtain ⟨i, hi⟩ := ha
          exact (⟨Fin.cast h (Fin.castAdd m i), (Fin.append_left v w i).trans hi⟩ :
            ∃ i', Fin.append v w (Fin.cast h.symm i') = k₀.app j PUnit.unit)
      have hr : ∀ a b, b ∈ smashPowBad K k₀ m j → Option.map₂ (fun v w i =>
          Fin.append v w (Fin.cast h.symm i)) a b ∈ smashPowBad K k₀ p j := by
        rintro (_ | v) (_ | w) hb
        · trivial
        · trivial
        · trivial
        · obtain ⟨i, hi⟩ := hb
          exact (⟨Fin.cast h (Fin.natAdd n i), (Fin.append_right v w i).trans hi⟩ :
            ∃ i', Fin.append v w (Fin.cast h.symm i') = k₀.app j PUnit.unit)
      rintro a a' (rfl | ⟨ha, ha'⟩) b b' (rfl | ⟨hb, hb'⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hr _ _ hb, hr _ _ hb'⟩
      · exact Or.inr ⟨hl _ _ ha, hl _ _ ha'⟩
      · exact Or.inr ⟨hl _ _ ha, hl _ _ ha'⟩) xy.1 xy.2
  naturality j j' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => by
    induction x using Quotient.ind with | _ a => ?_
    induction y using Quotient.ind with | _ b => ?_
    cases a with
    | none => rfl
    | some v =>
      cases b with
      | none => rfl
      | some w =>
        have key (x : Fin (n + m)) : Fin.append (fun a => K.map θ (v a)) (fun b => K.map θ (w b)) x
            = K.map θ (Fin.append v w x) := Fin.addCases (motive := fun x => Fin.append
              (fun a => K.map θ (v a)) (fun b => K.map θ (w b)) x = K.map θ (Fin.append v w x))
            (fun a => by rw [Fin.append_left, Fin.append_left])
            (fun b => by rw [Fin.append_right, Fin.append_right]) x
        exact Quotient.sound (Or.inl (congrArg some (funext fun i => key (Fin.cast h.symm i))))

def SymmetricRingSpectrum.smashPowers (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) (f : Δ[1] ⟶ K)
    (hf : (∂Δ[1]).ι ≫ f = toUnit _ ≫ k₀) : SymmetricRingSpectrum.{u} where
  R := smashPow K k₀
  base n := { app _ := TypeCat.ofHom fun _ => Quotient.mk _ none
              naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl }
  act n :=
    have ha (γ δ : Equiv.Perm (Fin n)) :
        smashPowPerm K k₀ n δ ≫ smashPowPerm K k₀ n γ = smashPowPerm K k₀ n (γ * δ) :=
      NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
        induction x using Quotient.ind with | _ p => ?_
        cases p <;> rfl)
    have h1 : smashPowPerm K k₀ n 1 = 𝟙 _ :=
      NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
        induction x using Quotient.ind with | _ p => ?_
        cases p <;> rfl)
    { toFun γ := { hom := smashPowPerm K k₀ n γ, inv := smashPowPerm K k₀ n γ⁻¹
                   hom_inv_id := by rw [ha, inv_mul_cancel, h1]
                   inv_hom_id := by rw [ha, mul_inv_cancel, h1] }
      map_one' := Iso.ext h1
      map_mul' γ δ := Iso.ext (ha γ δ).symm }
  act_base _ _ := rfl
  μ := smashPowMul K k₀
  μ_base_left _ _ _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _
    fun ⟨_, y⟩ => by induction y using Quotient.ind; rfl)
  μ_base_right _ _ _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _
    fun ⟨x, _⟩ => by
      induction x using Quotient.ind with | _ a => ?_
      cases a <;> rfl)
  μ_equivariant n m p h γ τ := by
    subst h
    have hL (q : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m q) =
        Fin.castAdd m (γ.symm q) := by
      rw [Equiv.symm_apply_eq]
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    have hR (q : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n q) =
        Fin.natAdd n (τ.symm q) := by
      rw [Equiv.symm_apply_eq]
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
    induction x using Quotient.ind with | _ a => ?_
    induction y using Quotient.ind with | _ b => ?_
    cases a with
    | none => rfl
    | some v =>
      cases b with
      | none => rfl
      | some w =>
        refine Quotient.sound (Or.inl (congrArg some (funext fun i => ?_)))
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v w) (hL a)).trans
            (Fin.append_left v w _)).symm
        · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v w) (hR b)).trans
            (Fin.append_right v w _)).symm
  ι₀ := { app _ := TypeCat.ofHom fun _ => Quotient.mk _ (some Fin.elim0)
          naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
            Quotient.sound (Or.inl (congrArg some (funext fun i => i.elim0))) }
  ι₁ := { app j := TypeCat.ofHom fun t => Quotient.mk _ (some fun _ => f.app j t)
          naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun t => Quotient.sound (Or.inl
            (congrArg (fun s => some fun _ => s) (NatTrans.naturality_apply f θ t))) }
  ι₁_boundary := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun t =>
    Quotient.sound (Or.inr ⟨Exists.intro 0 (ConcreteCategory.congr_hom (NatTrans.congr_app hf j) t),
      True.intro⟩))
  μ_assoc n m p := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, z⟩ => by
    induction x using Quotient.ind with | _ a => ?_
    induction y using Quotient.ind with | _ b => ?_
    induction z using Quotient.ind with | _ c => ?_
    cases a <;> cases b <;> cases c
    all_goals try rfl
    refine Quotient.sound (Or.inl (congrArg some (funext fun i => ?_)))
    simp only [Fin.cast_eq_self]
    rw [Fin.append_assoc]
    rfl)
  μ_unit_left n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨_, x⟩ => by
    induction x using Quotient.ind with | _ a => ?_
    cases a with
    | none => rfl
    | some v =>
      refine Quotient.sound (Or.inl (congrArg some (funext fun i => ?_)))
      change Fin.append Fin.elim0 v (Fin.cast (Nat.zero_add n).symm i) = v i
      rw [Fin.append_left_nil _ _ rfl]
      rfl)
  μ_unit_right n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ => by
    induction x using Quotient.ind with | _ a => ?_
    cases a with
    | none => rfl
    | some v =>
      refine Quotient.sound (Or.inl (congrArg some (funext fun i => ?_)))
      change Fin.append v Fin.elim0 (Fin.cast rfl i) = v i
      rw [Fin.append_right_nil _ _ rfl]
      rfl)
  μ_central n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
    induction x using Quotient.ind with | _ a => ?_
    cases a with
    | none => rfl
    | some v =>
      refine Quotient.sound (Or.inl (congrArg some (funext fun i => ?_)))
      change Fin.append v (fun _ => f.app j t) (Fin.cast rfl
        ((Equiv.Perm.blockShuffle n 1).symm i)) =
          Fin.append (fun _ => f.app j t) v (Fin.cast (Nat.add_comm 1 n).symm i)
      obtain ⟨q, rfl⟩ := (Equiv.Perm.blockShuffle n 1).surjective i
      rw [Equiv.symm_apply_apply]
      refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finAddFlip_apply_castAdd,
          finCongr_apply, Fin.cast_eq_self, Fin.append_left]
        rw [show Fin.cast (Nat.add_comm 1 n).symm (Fin.cast (Nat.add_comm 1 n)
          (Fin.natAdd 1 q)) = Fin.natAdd 1 q from Fin.ext rfl, Fin.append_right]
      · simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finAddFlip_apply_natAdd,
          finCongr_apply, Fin.cast_eq_self, Fin.append_right]
        rw [show Fin.cast (Nat.add_comm 1 n).symm (Fin.cast (Nat.add_comm 1 n)
          (Fin.castAdd n q)) = Fin.castAdd n q from Fin.ext rfl, Fin.append_left])

end SSet

namespace Projectivization

open scoped LinearAlgebra.Projectivization
open MvPolynomial

noncomputable def constantLine (n : ℕ) : ℙ ℂ (MvPolynomial (Fin n) ℂ) :=
  mk ℂ 1 one_ne_zero

noncomputable def permLine (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    ℙ ℂ (MvPolynomial (Fin n) ℂ) → ℙ ℂ (MvPolynomial (Fin n) ℂ) :=
  Projectivization.map (rename ⇑γ).toLinearMap (rename_injective _ γ.injective)

noncomputable def symmetricAlgebraMul (n m : ℕ) : ℙ ℂ (MvPolynomial (Fin n) ℂ) →
    ℙ ℂ (MvPolynomial (Fin m) ℂ) → ℙ ℂ (MvPolynomial (Fin (n + m)) ℂ) :=
  Projectivization.lift (fun p => Projectivization.lift (fun q =>
      mk ℂ (rename (Fin.castAdd m) p.1 * rename (Fin.natAdd n) q.1)
        (mul_ne_zero (fun h => p.2 (rename_injective _ (Fin.castAdd_injective n m)
            (h.trans (map_zero _).symm)))
          (fun h => q.2 (rename_injective _ (Fin.natAdd_injective m n)
            (h.trans (map_zero _).symm)))))
      (fun a b t hab => (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨t, by rw [hab, map_smul, mul_smul_comm]⟩))
    (fun a b t hab => funext fun L => by
      induction L using Projectivization.ind with
      | h q hq => exact (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨t, by rw [hab, map_smul, smul_mul_assoc]⟩)

end Projectivization
