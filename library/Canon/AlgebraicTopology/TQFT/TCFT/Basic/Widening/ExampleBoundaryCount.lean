import Canon.AlgebraicTopology.TQFT.TCFT.Basic
import Canon.Models.Given_0ba54afe


namespace TCFTBoundaryCountExample

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open Given_0ba54afe.GivenExample.Sol


def flipY : K →+ K where
  toFun f := ⟨f.c0, f.c1, -f.c2, -f.c3⟩
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp <;> ring

@[simp] theorem flipY_c0 (f : K) : (flipY f).c0 = f.c0 := rfl

@[simp] theorem flipY_c1 (f : K) : (flipY f).c1 = f.c1 := rfl

@[simp] theorem flipY_c2 (f : K) : (flipY f).c2 = -f.c2 := rfl

@[simp] theorem flipY_c3 (f : K) : (flipY f).c3 = -f.c3 := rfl

theorem flipY_mul (f g : K) : flipY (f * g) = flipY f * flipY g := by
  ext <;> simp <;> ring

theorem flipY_one : flipY 1 = 1 := by
  ext <;> simp

theorem flipY_smul (n : ℤ) (f : K) : flipY (n • f) = n • flipY f := by
  ext <;> simp

theorem flipY_d (f : K) : flipY (K.d f) = K.d (flipY f) := by
  ext <;> simp

theorem flipY_mem {n : ℤ} {f : K} (hf : f ∈ K.deg n) : flipY f ∈ K.deg n := by
  obtain ⟨h0, h1, h2, h3⟩ := hf
  exact ⟨fun h => by simp [h0 h], fun h => by simp [h1 h], fun h => by simp [h2 h],
    fun h => by simp [h3 h]⟩


structure KCodisc (X : Type) (t : X → X → X) : Type where
  pt : X

variable {X : Type} {t : X → X → X}

instance : Category.{0, 0} (KCodisc X t) where
  Hom _ _ := K
  id _ := (1 : K)
  comp f g := (g * f : K)
  id_comp f := K.mul_one' f
  comp_id f := K.one_mul' f
  assoc f g h := (K.mul_assoc' h g f).symm

instance : Preadditive (KCodisc X t) where
  homGroup _ _ := inferInstanceAs (AddCommGroup K)
  add_comp _ _ _ f f' g := K.mul_add' g f f'
  comp_add _ _ _ f g g' := K.add_mul' g g' f

instance : ChainDGCategory ℤ (KCodisc X t) where
  homDeg _ _ := K.deg
  decomposition _ _ := K.decomposition
  d _ _ := K.d
  d_mem := fun h => K.d_mem h
  d_d := fun f => K.d_d f
  id_mem := fun _ => K.one_mem
  comp_mem := fun {_ _ _ p q _ _} hf hg => (add_comm q p) ▸ K.mul_mem hg hf
  d_comp := fun f _ hg => K.leibniz f hg

def isoOne (P Q : KCodisc X t) : P ≅ Q where
  hom := (1 : K)
  inv := (1 : K)
  hom_inv_id := K.one_mul' 1
  inv_hom_id := K.one_mul' 1

instance : DGSymmetricMonoidalCategory ℤ (KCodisc X t) where
  tensorObj P Q := ⟨t P.pt Q.pt⟩
  tensorHom := K.mulL
  tensorHom_mem := fun hf hg => K.mul_mem hf hg
  d_tensorHom := fun g hf => K.leibniz g hf
  tensorHom_id := fun _ _ => K.one_mul' 1
  tensorHom_comp := fun f' g _ hf hg' => K.interchange f' g hf hg'
  associator _ _ _ := isoOne _ _
  associator_mem := fun _ _ _ => ⟨K.one_mem, K.d_one⟩
  associator_naturality := fun f g h => K.assoc_nat f g h
  braiding _ _ := isoOne _ _
  braiding_mem := fun _ _ => ⟨K.one_mem, K.d_one⟩
  braiding_naturality := fun hf hg => K.braid_nat hf hg
  pentagon := fun _ _ _ _ => K.pentagon_aux
  hexagon := fun _ _ _ => K.hexagon_aux
  symmetry := fun _ _ => K.one_mul' 1

abbrev OCK (Λ : Type) : Type := KCodisc (OpenClosedBoundary Λ) OpenClosedBoundary.union

abbrev CountK : Type := KCodisc ℕ (· + ·)


variable (Λ : Type) in
def countFunctor : DGSymmetricMonoidalFunctor ℤ (OCK Λ) CountK where
  obj α := ⟨α.pt.numClosed + α.pt.numOpen⟩
  map f := flipY f
  map_id _ := flipY_one
  map_comp f g := flipY_mul g f
  map_add f g := map_add flipY f g
  map_smul r f := flipY_smul r f
  map_mem h := flipY_mem h
  map_d f := flipY_d f
  μ _ _ := K.three
  μ_mem _ _ := ⟨K.three_mem, K.d_three⟩
  μ_natural f g := by
    have e : flipY (K.mulL f g) = flipY f * flipY g := flipY_mul f g
    show K.three * (flipY f * flipY g) = flipY (K.mulL f g) * K.three
    rw [e]
    exact K.three_comm _
  associativity _ _ _ := rfl
  symmetry _ _ := rfl

theorem countFunctor_isHSplit (Λ : Type) : (countFunctor Λ).IsHSplit := fun _ _ =>
  ⟨⟨(Quotient.functor (zeroBoundaryRel CountK)).map
      (⟨(1 : K), ⟨K.one_mem, K.d_one⟩⟩ : (⟨_⟩ : ZeroCycleCategory CountK) ⟶ ⟨_⟩),
    ((Quotient.functor (zeroBoundaryRel CountK)).map_comp _ _).symm.trans
      ((CategoryTheory.Quotient.sound _ ⟨K.x, K.x_mem, K.d_x⟩).trans
        ((Quotient.functor (zeroBoundaryRel CountK)).map_id _)),
    ((Quotient.functor (zeroBoundaryRel CountK)).map_comp _ _).symm.trans
      ((CategoryTheory.Quotient.sound _ ⟨K.x, K.x_mem, K.d_x'⟩).trans
        ((Quotient.functor (zeroBoundaryRel CountK)).map_id _))⟩⟩

def countOC : OpenClosedTCFT ℤ CountK OCK :=
  ⟨Bool, countFunctor Bool, countFunctor_isHSplit Bool⟩


def relabel {Λ Λ' : Type} (f : Λ → Λ') : DGSymmetricMonoidalFunctor ℤ (OCK Λ) (OCK Λ') where
  obj α := ⟨⟨α.pt.numClosed, α.pt.numOpen, f ∘ α.pt.src, f ∘ α.pt.tgt⟩⟩
  map g := g
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := (1 : K)
  μ_mem _ _ := ⟨K.one_mem, K.d_one⟩
  μ_natural g g' := by
    show (1 : K) * K.mulL g g' = K.mulL g g' * 1
    rw [K.one_mul', K.mul_one']
  associativity _ _ _ := rfl
  symmetry _ _ := rfl

def swapNatTrans : DGSymmetricMonoidalNatTrans (countFunctor Bool)
    ((relabel not).comp (countFunctor Bool)) where
  app _ := (1 : K)
  app_mem _ := ⟨K.one_mem, K.d_one⟩
  naturality g := by
    show (1 : K) * flipY g = flipY g * 1
    rw [K.one_mul', K.mul_one']
  app_μ _ _ := rfl

def swapOCHom : OpenClosedTCFT.Hom relabel countOC countOC :=
  ⟨not, swapNatTrans⟩


def circle : OCK Bool := ⟨⟨1, 0, Fin.elim0, Fin.elim0⟩⟩

def strip (l₁ l₂ : Bool) : OCK Bool := ⟨OpenClosedBoundary.interval l₁ l₂⟩

theorem countOC_μ_not_isIso (α β : OCK Bool) :
    ¬ IsIso (countOC.toDGSymmetricMonoidalFunctor.μ α β) := by
  rintro ⟨g, hg, -⟩
  exact K.three_not_invertible g hg

theorem countOC_map_y_ne (α β : OCK Bool) :
    countOC.toDGSymmetricMonoidalFunctor.map (X := α) (Y := β) (⟨0, 0, 1, 0⟩ : K) ≠
      (⟨0, 0, 1, 0⟩ : K) := by
  intro h
  have h2 := congrArg K.c2 h
  simp [countOC, countFunctor] at h2

theorem countOC_obj :
    (countOC.toDGSymmetricMonoidalFunctor.obj (tensorObj (strip true false) circle)).pt = 2 ∧
      (countOC.toDGSymmetricMonoidalFunctor.obj ⟨⟨0, 0, Fin.elim0, Fin.elim0⟩⟩).pt = 0 ∧
      (countOC.toDGSymmetricMonoidalFunctor.obj (strip true false)).pt = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [countOC, countFunctor, strip, circle, tensorObj,
    OpenClosedBoundary.union, OpenClosedBoundary.interval]

theorem relabel_not_strip :
    strip true false ≠ strip false true ∧
      (relabel not).obj (strip true false) = strip false true := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' := congrArg
      (fun α : OCK Bool => if hα : 0 < α.pt.numOpen then α.pt.src ⟨0, hα⟩ else false) h
    simp [strip, OpenClosedBoundary.interval] at h'
  · simp only [relabel, strip, OpenClosedBoundary.interval]
    rfl

theorem swapOCHom_toFun : swapOCHom.toFun true = false ∧ swapOCHom.toFun ≠ id := by
  refine ⟨rfl, fun h => ?_⟩
  exact Bool.false_ne_true (congrFun h true)

end TCFTBoundaryCountExample
