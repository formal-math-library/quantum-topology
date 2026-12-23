/-
Presented 2-categories along rescalings of the generators.
-/
import Canon.Bicategory.Presented
import Canon.Bicategory.Presented.Graded
import Canon.Bicategory.Shifted

/-!
# Presented 2-categories along rescalings of the generators

Multiplying every generator by a unit of the ground ring maps diagrams to multiples of themselves.
If each relation goes to a unit multiple of a relation, this gives a functor on the categories of
shifted 1-morphisms which fixes the objects; if the inverse units do the same, it is an
equivalence.

## Main definitions

* `CategoryTheory.Bicategory.Shifted.liftDegree`: a functor that keeps degrees, on shifted
  1-morphisms.
* `PresentedBicategory.rescale`: the map on combinations of diagrams.
* `PresentedBicategory.Rescaling.shiftedFunctor`: the functor of shifted 1-morphisms.

## Main statements

* `PresentedBicategory.Rescaling.isEquivalence_shiftedFunctor`: it is an equivalence.
-/

universe u₁ u₂ u₃ u₄

noncomputable section

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.Shifted

universe w v u w' v' u'

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {C : Type u'} [Bicategory.{w', v'} C] [∀ a b : C, Preadditive (a ⟶ b)] [Grading C]
  {a b : B} {a' b' : C} (F : (a ⟶ b) ⥤ (a' ⟶ b'))
  (hF : ∀ {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g}, η ∈ Grading.deg f g n →
    F.map η ∈ Grading.deg (F.obj f) (F.obj g) n)

/-- A functor of 1-morphisms that keeps degrees, on the shifted 1-morphisms. -/
def liftDegree : ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b) ⥤
    ((Shifted.mk a' : Shifted C) ⟶ Shifted.mk b') where
  obj M := Hom.mk (F.obj M.1) M.2
  map φ := ⟨F.map φ.1, hF φ.2⟩
  map_id M := Subtype.ext (F.map_id M.1)
  map_comp φ ψ := Subtype.ext (F.map_comp φ.1 ψ.1)

instance liftDegree_additive [F.Additive] : (liftDegree F hF).Additive where
  map_add {_ _ φ ψ} := Subtype.ext (F.map_add (f := φ.1) (g := ψ.1))

/-- If the functor is faithful, full in every degree and surjective on 1-morphisms, it is an
equivalence of the shifted 1-morphisms. -/
theorem isEquivalence_liftDegree
    (hinj : ∀ {f g : a ⟶ b} (η η' : f ⟶ g), F.map η = F.map η' → η = η')
    (hfull : ∀ {f g : a ⟶ b} {n : ℤ} (θ : F.obj f ⟶ F.obj g),
      θ ∈ Grading.deg (F.obj f) (F.obj g) n → ∃ η ∈ Grading.deg f g n, F.map η = θ)
    (hobj : Function.Surjective F.obj) : (liftDegree F hF).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (hinj _ _ (congrArg Subtype.val h))⟩
  full := ⟨fun φ => by
    obtain ⟨η, hη, e⟩ := hfull φ.1 φ.2
    exact ⟨⟨η, hη⟩, Subtype.ext e⟩⟩
  essSurj := ⟨fun M => by
    obtain ⟨f, hf⟩ := hobj M.1
    exact ⟨Hom.mk f M.2, ⟨eqToIso (Hom.ext hf rfl)⟩⟩⟩

end CategoryTheory.Bicategory.Shifted

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]

/-- The map of combinations of diagrams that multiplies every generator by its unit. -/
def rescale (a : G → kˣ) : PreCell k L G →ₐ[k] PreCell k L G :=
  FreeAlgebra.lift k fun l => (a l.2.1 : k) • FreeAlgebra.ι k l

/-- The image of a layer. -/
@[simp]
theorem rescale_ι (a : G → kˣ) (l : Layer L G) :
    rescale a (FreeAlgebra.ι k l) = (a l.2.1 : k) • FreeAlgebra.ι k l :=
  FreeAlgebra.lift_ι_apply _ _

/-- A diagram goes to a multiple of itself. -/
theorem rescale_prod (a : G → kˣ) (d : List (Layer L G)) :
    rescale a (d.map (FreeAlgebra.ι k)).prod =
      ((d.map fun l => a l.2.1).prod : k) • (d.map (FreeAlgebra.ι k)).prod := by
  induction d with
  | nil => simp
  | cons l d ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, rescale_ι, ih, Units.val_mul,
      smul_mul_smul_comm]

/-- Rescaling commutes with writing words on both sides. -/
theorem rescale_whisk (a : G → kˣ) (u v : List L) (m : PreCell k L G) :
    rescale a (whisk k u v m) = whisk k u v (rescale a m) := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    (rescale a).comp (whisk k u v) = (whisk k u v).comp (rescale a)) m
  simp [whisk]

/-- The inverse units undo a rescaling. -/
theorem rescale_inv_rescale (a : G → kˣ) (m : PreCell k L G) :
    rescale (fun g => (a g)⁻¹) (rescale a m) = m := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    (rescale fun g => (a g)⁻¹).comp (rescale a) = AlgHom.id k _) m
  simp [smul_smul]

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R R' : X → List L → List L → Set (PreCell k L G)} (a : G → kˣ)

/-- Combinations of diagrams go to combinations of diagrams. -/
theorem rescale_mem_cells {x₀ : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod x₀ x y) :
    rescale a m ∈ cells k act reg dom cod x₀ x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [rescale_prod]
    exact Submodule.smul_mem _ _ (prod_mem_cells hd)
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- An interchange element goes to a multiple of itself. -/
theorem exists_rescale_exch {x₀ : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ exch k act reg dom cod x₀ x y) : ∃ c : kˣ, rescale a m = (c : k) • m := by
  obtain ⟨p, g, q, g', r, -, -, rfl⟩ := hm
  refine ⟨a g * a g', ?_⟩
  simp only [map_sub, map_mul, rescale_ι, smul_mul_smul_comm, smul_sub, Units.val_mul]
  rw [mul_comm (a g' : k) (a g : k)]

/-- Rescalings that send every relation of `R` to a unit multiple of one of `R'`. -/
def Rescaling (R R' : X → List L → List L → Set (PreCell k L G)) : Prop :=
  ∀ x₀ x y ρ, ρ ∈ R x₀ x y → ∃ c : kˣ, ∃ ρ' ∈ R' x₀ x y, rescale a ρ = (c : k) • ρ'

namespace Rescaling

variable {a} (hR : Rescaling a R R')

include hR

/-- Relations go to relations. -/
theorem rescale_mem_ideal {x₀ : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ ideal k act reg dom cod R x₀ x y) :
    rescale a m ∈ ideal k act reg dom cod R' x₀ x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    obtain ⟨c, ρ', hρ', e⟩ : ∃ c : kˣ, ∃ ρ', (ρ' ∈ R' (wordAct act v x₀) x' y' ∨
        ρ' ∈ exch k act reg dom cod (wordAct act v x₀) x' y') ∧
        rescale a ρ = (c : k) • ρ' := by
      rcases hρR with h | h
      · obtain ⟨c, ρ', h', e⟩ := hR _ _ _ _ h
        exact ⟨c, ρ', .inl h', e⟩
      · obtain ⟨c, e⟩ := exists_rescale_exch a h
        exact ⟨c, ρ, .inr h, e⟩
    have hc : ρ' ∈ cells k act reg dom cod (wordAct act v x₀) x' y' := by
      have := Submodule.smul_mem _ ((c⁻¹ : kˣ) : k) (rescale_mem_cells a hρ)
      rwa [e, smul_smul, Units.inv_mul, one_smul] at this
    rw [map_mul, map_mul, rescale_whisk, e, map_smul, mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨u, v, x', y', ρ', _, _, hρ', hc, rescale_mem_cells a hα, rescale_mem_cells a hβ, rfl⟩)
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- The map of 2-morphisms. -/
def homMap (x₀ : X) (x y : List L) :
    Hom₂ k act reg dom cod R x₀ x y →ₗ[k] Hom₂ k act reg dom cod R' x₀ x y :=
  Submodule.mapQ _ _
    ((rescale a).toLinearMap.restrict fun _ hm => rescale_mem_cells a hm)
    fun _ hm => hR.rescale_mem_ideal hm

variable {gdeg : G → ℤ}

omit hR in
/-- Rescaling keeps the homogeneous parts. -/
theorem rescale_mem_homogeneousPart {m : PreCell k L G} {n : ℤ}
    (hm : m ∈ PreCell.homogeneousPart k gdeg n) :
    rescale a m ∈ PreCell.homogeneousPart k gdeg n := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    rw [rescale_prod]
    exact Submodule.smul_mem _ _ (prod_mem_homogeneousPart _)
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- The map of 2-morphisms keeps degrees. -/
theorem homMap_mem_degree {x₀ : X} {x y : List L} {φ : Hom₂ k act reg dom cod R x₀ x y} {n : ℤ}
    (hφ : φ ∈ Hom₂.degree gdeg R x₀ x y n) :
    hR.homMap x₀ x y φ ∈ Hom₂.degree gdeg R' x₀ x y n := by
  obtain ⟨m, hm, hmn, rfl⟩ := Hom₂.mem_degree_iff.1 hφ
  exact Hom₂.mem_degree_iff.2
    ⟨_, rescale_mem_cells a hm, rescale_mem_homogeneousPart hmn, rfl⟩

/-- The maps of a rescaling and of the inverse units are inverse to each other. -/
theorem homMap_homMap (hR' : Rescaling (fun g => (a g)⁻¹) R' R) {x₀ : X} {x y : List L}
    (φ : Hom₂ k act reg dom cod R x₀ x y) : hR'.homMap x₀ x y (hR.homMap x₀ x y φ) = φ := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk φ
  exact Hom₂.mk_congr (rescale_inv_rescale a m)

/-- The functor on the categories of 1-morphisms. -/
def homFunctor (x₀ y₀ : X) :
    ((mk x₀ : PresentedBicategory k act reg dom cod R) ⟶ mk y₀) ⥤
      ((mk x₀ : PresentedBicategory k act reg dom cod R') ⟶ mk y₀) where
  obj f := ⟨f.1, f.2⟩
  map φ := hR.homMap _ _ _ φ
  map_id _ := Hom₂.mk_congr (map_one (rescale a))
  map_comp φ ψ := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk φ
    obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk ψ
    exact Hom₂.mk_congr (map_mul (rescale a) m m')

instance homFunctor_additive (x₀ y₀ : X) : (hR.homFunctor x₀ y₀ (act := act) (reg := reg)
    (dom := dom) (cod := cod)).Additive where
  map_add := map_add _ _ _

variable (gdeg)
  (hh : ∀ x₀ x y ρ, ρ ∈ R x₀ x y → ρ ∈ cells k act reg dom cod x₀ x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
  (hh' : ∀ x₀ x y ρ, ρ ∈ R' x₀ x y → ρ ∈ cells k act reg dom cod x₀ x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)

/-- The functor on the categories of shifted 1-morphisms. -/
def shiftedFunctor (x₀ y₀ : X) :
    letI := grading gdeg hh
    letI := grading gdeg hh'
    ((Shifted.mk (PresentedBicategory.mk x₀) : Shifted
        (PresentedBicategory k act reg dom cod R)) ⟶ Shifted.mk (PresentedBicategory.mk y₀)) ⥤
      ((Shifted.mk (PresentedBicategory.mk x₀) : Shifted
          (PresentedBicategory k act reg dom cod R')) ⟶
        Shifted.mk (PresentedBicategory.mk y₀)) :=
  letI := grading gdeg hh
  letI := grading gdeg hh'
  Shifted.liftDegree (hR.homFunctor x₀ y₀) fun h => hR.homMap_mem_degree h

/-- A rescaling whose inverse is one gives an equivalence. -/
theorem isEquivalence_shiftedFunctor (hR' : Rescaling (fun g => (a g)⁻¹) R' R) (x₀ y₀ : X) :
    letI := grading gdeg hh
    letI := grading gdeg hh'
    (hR.shiftedFunctor gdeg hh hh' x₀ y₀).IsEquivalence := by
  let := grading gdeg hh
  let := grading gdeg hh'
  refine Shifted.isEquivalence_liftDegree (hR.homFunctor x₀ y₀)
    (fun h => hR.homMap_mem_degree h) (fun η η' h => ?_) (fun θ hθ => ?_)
    fun f => ⟨⟨f.1, f.2⟩, rfl⟩
  · exact (hR.homMap_homMap hR' η).symm.trans
      ((congrArg (hR'.homMap _ _ _) h).trans (hR.homMap_homMap hR' η'))
  · refine ⟨_, hR'.homMap_mem_degree hθ, ?_⟩
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk θ
    refine Hom₂.mk_congr ?_
    show rescale a (rescale (fun g => (a g)⁻¹) m) = m
    simpa using rescale_inv_rescale (fun g => (a g)⁻¹) m

end Rescaling

end PresentedBicategory
