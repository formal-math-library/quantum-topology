/-
Lemmas only: products and images of chain complexes of modules, in elements.
-/
import Canon.Lemmas.Algebra.Homology.FreeComparison
import Mathlib.LinearAlgebra.Prod

/-!
# Products and images of chain complexes, in elements

The product of two chain complexes of modules and the image of a chain map, with their modules
given as products and submodules.  A product of maps bijective on homology is bijective on
homology.

* `ChainComplex.prodComplex`, `ChainComplex.prodDesc`, `ChainComplex.prodLift`,
  `ChainComplex.prodMap`;
* `ChainComplex.rangeComplex`, `ChainComplex.toRange`, `ChainComplex.rangeι`;
* `ChainComplex.InjectiveOnHomology.prodMap`, `ChainComplex.SurjectiveOnHomology.prodMap`.
-/

universe v w

open CategoryTheory

namespace ChainComplex

variable {A : Type v} [Ring A] {K L M N : ChainComplex (ModuleCat.{w} A) ℕ}

/-- The product of two chain complexes, with the products of the modules. -/
noncomputable abbrev prodComplex (K L : ChainComplex (ModuleCat.{w} A) ℕ) :
    ChainComplex (ModuleCat.{w} A) ℕ where
  X n := ModuleCat.of A (K.X n × L.X n)
  d i j := ModuleCat.ofHom ((K.d i j).hom.prodMap (L.d i j).hom)
  shape i j h := by
    rw [K.shape i j h, L.shape i j h]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Prod.ext (congrArg (fun f => f.hom x.1) (K.d_comp_d i j k))
      (congrArg (fun f => f.hom x.2) (L.d_comp_d i j k)))

/-- The differential of the product is componentwise. -/
theorem prodComplex_d_apply (n : ℕ) (x : (prodComplex K L).X (n + 1)) :
    ((prodComplex K L).d (n + 1) n).hom x =
      ((K.d (n + 1) n).hom x.1, (L.d (n + 1) n).hom x.2) :=
  rfl

/-- The map into a product with the given components. -/
noncomputable def prodLift (f : M ⟶ K) (g : M ⟶ L) : M ⟶ prodComplex K L where
  f n := ModuleCat.ofHom ((f.f n).hom.prod (g.f n).hom)
  comm' := by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (prodComplex_d_apply j _).trans
      (Prod.ext (map_d_apply f j x).symm (map_d_apply g j x).symm)

/-- The map out of a product with the given components. -/
noncomputable def prodDesc (f : K ⟶ M) (g : L ⟶ M) : prodComplex K L ⟶ M where
  f n := ModuleCat.ofHom ((f.f n).hom.coprod (g.f n).hom)
  comm' := by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show (M.d (j + 1) j).hom ((f.f (j + 1)).hom x.1 + (g.f (j + 1)).hom x.2) =
      (f.f j).hom ((K.d (j + 1) j).hom x.1) + (g.f j).hom ((L.d (j + 1) j).hom x.2)
    rw [map_add, map_d_apply f, map_d_apply g]

/-- The product of two chain maps. -/
noncomputable def prodMap (f : K ⟶ M) (g : L ⟶ N) : prodComplex K L ⟶ prodComplex M N where
  f n := ModuleCat.ofHom ((f.f n).hom.prodMap (g.f n).hom)
  comm' := by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine (prodComplex_d_apply j _).trans (Eq.trans ?_
      (congrArg (Prod.map (f.f j).hom (g.f j).hom) (prodComplex_d_apply j x)).symm)
    exact Prod.ext (map_d_apply f j x.1).symm (map_d_apply g j x.2).symm

theorem prodMap_apply (f : K ⟶ M) (g : L ⟶ N) (n : ℕ) (x : (prodComplex K L).X n) :
    ((prodMap f g).f n).hom x = ((f.f n).hom x.1, (g.f n).hom x.2) :=
  rfl

/-- A pair is a cycle exactly when both components are. -/
theorem isChainCycle_prodComplex {n : ℕ} {x : (prodComplex K L).X n} :
    IsChainCycle (prodComplex K L) n x ↔ IsChainCycle K n x.1 ∧ IsChainCycle L n x.2 := by
  cases n with
  | zero => exact iff_of_true trivial ⟨trivial, trivial⟩
  | succ n =>
    show ((prodComplex K L).d (n + 1) n).hom x = 0 ↔ _
    rw [prodComplex_d_apply]
    exact Prod.ext_iff

/-- A product of maps injective on homology is injective on homology. -/
theorem InjectiveOnHomology.prodMap {f : K ⟶ M} {g : L ⟶ N} (hf : InjectiveOnHomology f)
    (hg : InjectiveOnHomology g) : InjectiveOnHomology (ChainComplex.prodMap f g) := by
  rintro n c hc ⟨w, hw⟩
  rw [prodMap_apply, prodComplex_d_apply, Prod.ext_iff] at hw
  obtain ⟨hc₁, hc₂⟩ := isChainCycle_prodComplex.1 hc
  obtain ⟨a, ha⟩ := hf n _ hc₁ ⟨_, hw.1⟩
  obtain ⟨b, hb⟩ := hg n _ hc₂ ⟨_, hw.2⟩
  exact ⟨(a, b), (Prod.ext ha hb).trans (prodComplex_d_apply n (a, b)).symm⟩

/-- A product of maps surjective on homology is surjective on homology. -/
theorem SurjectiveOnHomology.prodMap {f : K ⟶ M} {g : L ⟶ N} (hf : SurjectiveOnHomology f)
    (hg : SurjectiveOnHomology g) : SurjectiveOnHomology (ChainComplex.prodMap f g) := by
  intro n r hr
  obtain ⟨hr₁, hr₂⟩ := isChainCycle_prodComplex.1 hr
  obtain ⟨a, s, ha, hs⟩ := hf n _ hr₁
  obtain ⟨b, t, hb, ht⟩ := hg n _ hr₂
  refine ⟨(a, b), (s, t), isChainCycle_prodComplex.2 ⟨ha, hb⟩, ?_⟩
  rw [prodMap_apply, prodComplex_d_apply]
  exact Prod.ext hs ht

/-- The image of a chain map. -/
noncomputable abbrev rangeComplex (f : K ⟶ M) : ChainComplex (ModuleCat.{w} A) ℕ where
  X n := ModuleCat.of A (LinearMap.range (f.f n).hom)
  d i j := ModuleCat.ofHom ((M.d i j).hom.restrict fun _ ⟨x, hx⟩ =>
    ⟨(K.d i j).hom x, by
      rw [← hx, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ← ModuleCat.hom_comp, f.comm]⟩)
  shape i j h := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (congrArg (fun g => g.hom x.1) (M.shape i j h)))
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (congrArg (fun g => g.hom x.1) (M.d_comp_d i j k)))

theorem rangeComplex_d_apply (f : K ⟶ M) (n : ℕ) (x : (rangeComplex f).X (n + 1)) :
    (((rangeComplex f).d (n + 1) n).hom x).1 = (M.d (n + 1) n).hom x.1 :=
  rfl

/-- The inclusion of the image. -/
noncomputable def rangeι (f : K ⟶ M) : rangeComplex f ⟶ M where
  f n := ModuleCat.ofHom (LinearMap.range (f.f n).hom).subtype
  comm' := by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (rangeComplex_d_apply f j x).symm)

/-- The map onto the image. -/
noncomputable def toRange (f : K ⟶ M) : K ⟶ rangeComplex f where
  f n := ModuleCat.ofHom (f.f n).hom.rangeRestrict
  comm' := by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact (rangeComplex_d_apply f j _).trans (map_d_apply f j x).symm

theorem surjective_toRange (f : K ⟶ M) (n : ℕ) : Function.Surjective ((toRange f).f n).hom :=
  (f.f n).hom.surjective_rangeRestrict

theorem ker_toRange (f : K ⟶ M) (n : ℕ) :
    LinearMap.ker ((toRange f).f n).hom = LinearMap.ker (f.f n).hom :=
  (f.f n).hom.ker_rangeRestrict

end ChainComplex
