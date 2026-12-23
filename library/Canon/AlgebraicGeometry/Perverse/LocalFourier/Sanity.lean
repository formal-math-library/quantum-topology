import Canon.AlgebraicGeometry.Perverse.LocalFourier
import Canon.Lemmas.ComplementaryLemmas.LocalTrait.CharacterCount
import Canon.Lemmas.ComplementaryLemmas.LocalTrait.DenseSubgroup
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Instances.ZMod

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Scheme.PullPushFormalism

variable {F : PullPushFormalism.{u + 1, u, u}} {D A S : Scheme.{u}} {d : D ⟶ S} {a : A ⟶ S}
  [∀ X, Preadditive (F.D X)] [∀ X, HasZeroObject (F.D X)] [∀ X, HasShift (F.D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (F.D X) n).Additive] [∀ X, Pretriangulated (F.D X)]
  {sp : StrictSpecialization.{u} D}

/-- `Φ₁(K) = 0` exactly when the specialisation map `K|_{∞₁} → Ψ₁(K)` is invertible.
Catalogue: rt-not-nearby-cycles-vanishing-cycles-functors. -/
theorem ChartVanishingCycles.isZero_iff (Φ : F.ChartVanishingCycles d a sp)
    (K : F.D (pullback d a)) :
    IsZero (Φ.functor.obj K) ↔ IsIso ((F.specializationMap (pullback.fst d a) sp).app K) :=
  Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ (Φ.distinguished K)

/-- A complex ULA relative to `pr₁` has no vanishing cycles on the chart.
Catalogue: rt-not-nearby-cycles-vanishing-cycles-functors. -/
theorem ChartVanishingCycles.isZero_of_ula (Φ : F.ChartVanishingCycles d a sp)
    (K : F.D (pullback d a)) (hK : F.IsUniversallyLocallyAcyclic (pullback.fst d a) K) :
    IsZero (Φ.functor.obj K) :=
  (ChartVanishingCycles.isZero_iff Φ K).2 (hK sp)

end AlgebraicGeometry.Scheme.PullPushFormalism

namespace FDRep

variable {E : Type u} [Field E] {G H : Type u} [Group G] [Group H] [Fintype H]

open Representation

/-- The kernel of a surjective linear form has codimension one. -/
lemma finrank_ker_add_one {V : Type u} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (φ : V →ₗ[E] E) (hφ : Function.Surjective φ) :
    Module.finrank E (LinearMap.ker φ) + 1 = Module.finrank E V := by
  rw [← LinearMap.finrank_range_add_finrank_ker φ, LinearMap.range_eq_top.2 hφ, finrank_top,
    Module.finrank_self, add_comm]

/-- `dim Ker ε_H = |H| − 1`.
Catalogue: rt-con-explicit-realization-art-h-artin-representation-via-local-fo. -/
theorem finrank_augmentationKernel (q : G →* H) :
    Module.finrank E (augmentationKernel (E := E) q) = Fintype.card H - 1 := by
  classical
  change Module.finrank E (augmentationSubmodule H E) = _
  have hs := finrank_ker_add_one (E := E) (V := H → E)
    (⟨⟨fun f => ∑ x, f x, fun _ _ => Finset.sum_add_distrib⟩, fun c f => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]⟩) fun c =>
        ⟨Pi.single 1 c, by simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_pi_single',
          Finset.mem_univ, ↓reduceIte]⟩
  rw [Module.finrank_fintype_fun_eq_card] at hs
  exact Nat.eq_sub_of_add_eq hs

omit [Group H] in
/-- The constant function `1` is not in `Ker ε_H` when `|H|` is invertible in `E`.
Catalogue: rt-con-explicit-realization-art-h-artin-representation-via-local-fo. -/
theorem one_notMem_augmentationSubmodule (hc : (Fintype.card H : E) ≠ 0) :
    (fun _ => (1 : E)) ∉ augmentationSubmodule H E := fun h => by
  have h' : ∑ _x : H, (1 : E) = 0 := h
  exact hc (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h')

/-- `G` acts on `Ker ε_H` by left translation through `q`: `(g f)(q g) = f(1)`.
Catalogue: rt-con-explicit-realization-art-h-artin-representation-via-local-fo. -/
theorem augmentationKernel_ρ_apply_self (q : G →* H) (g : G)
    (f : augmentationSubmodule H E) :
    ((augmentationKernel (E := E) q).ρ g f).1 (q g) = f.1 1 := by
  change f.1 ((q g)⁻¹ * q g) = f.1 1
  rw [inv_mul_cancel]

/-- Right translations compose as a right action: `R_h ≫ R_{h'} = R_{hh'}`.
Catalogue: rt-con-explicit-realization-art-h-artin-representation-via-local-fo. -/
theorem rightTranslation_comp (q : G →* H) (h h' : H) :
    rightTranslation (E := E) q h ≫ rightTranslation q h' = rightTranslation q (h * h') := by
  apply Action.Hom.ext; apply InducedCategory.hom_ext; apply ModuleCat.hom_ext
  refine LinearMap.ext fun (f : augmentationSubmodule H E) => Subtype.ext (funext fun x => ?_)
  exact congrArg f.1 (by group)

/-- `R_1 = 𝟙`.
Catalogue: rt-con-explicit-realization-art-h-artin-representation-via-local-fo. -/
theorem rightTranslation_one (q : G →* H) : rightTranslation (E := E) q 1 = 𝟙 _ := by
  apply Action.Hom.ext; apply InducedCategory.hom_ext; apply ModuleCat.hom_ext
  refine LinearMap.ext fun (f : augmentationSubmodule H E) => Subtype.ext (funext fun x => ?_)
  exact congrArg f.1 (by group)

omit [Group G] in
/-- `Ker ε_H` agrees with Mathlib's: under `E^H ≃ E[H]`, `augmentationSubmodule H E` is
`Representation.Coinvariants.ker (Representation.leftRegular E H)`.
Catalogue: rt-con-explicit-realization-art-h-artin-representation-via-local-fo. -/
theorem map_augmentationSubmodule_eq_coinvariantsKer :
    (augmentationSubmodule H E).map ((MonoidAlgebra.coeffLinearEquiv E).symm.toLinearMap ∘ₗ
        (Finsupp.linearEquivFunOnFinite E E H).symm.toLinearMap) =
      Coinvariants.ker (leftRegular E H) := by
  rw [FiniteCyclicGroup.coinvariantsKer_leftRegular_eq_ker]
  ext x
  rw [Submodule.mem_map, LinearMap.mem_ker]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa only [Finsupp.linearCombination, LinearEquiv.comp_coe, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, MonoidAlgebra.coeffLinearEquiv_symm_apply, LinearMap.coe_comp,
      Finsupp.coe_lsum, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one,
      implies_true, Finsupp.sum_fintype, Function.comp_apply,
      MonoidAlgebra.coeffLinearEquiv_apply, Finsupp.linearEquivFunOnFinite_symm_apply,
      LinearMap.coe_mk, AddHom.coe_mk] using LinearMap.mem_ker.1 hf
  · intro hx
    refine ⟨Finsupp.linearEquivFunOnFinite E E H (MonoidAlgebra.coeffLinearEquiv E x), ?_, ?_⟩
    · simpa only [augmentationSubmodule, MonoidAlgebra.coeffLinearEquiv_apply,
        LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.linearEquivFunOnFinite_apply,
        Finsupp.linearCombination, LinearMap.coe_comp, Finsupp.coe_lsum,
        LinearMap.coe_smulRight, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one, implies_true,
        Finsupp.sum_fintype, LinearEquiv.coe_coe, Function.comp_apply] using hx
    · simp only [LinearEquiv.comp_coe, MonoidAlgebra.coeffLinearEquiv_apply,
        LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        MonoidAlgebra.coeffLinearEquiv_symm_apply]

end FDRep

namespace CategoryTheory.ShriekSheafFormalism.LocalFourierModel

open ComplementaryLemmas.LocalTrait

/-- An additive monoid as an additive monoid object of `Type`. -/
instance addMonObjOfAddMonoid (M : Type) [AddMonoid M] : AddMonObj M where
  zero := ↾fun _ => 0
  add := ↾fun p => p.1 + p.2
  zero_add := by ext ⟨_, x⟩; exact zero_add x
  add_zero := by ext ⟨x, _⟩; exact add_zero x
  add_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.add_assoc x y z

/-- A monoid as a monoid object of `Type`. -/
instance monObjOfMonoid (M : Type) [Monoid M] : MonObj M where
  one := ↾fun _ => 1
  mul := ↾fun p => p.1 * p.2
  one_mul := by ext ⟨_, x⟩; exact one_mul x
  mul_one := by ext ⟨x, _⟩; exact mul_one x
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.mul_assoc x y z

/-- An object of the function-level model, a degree `ofAdd d` and an `𝔽₁₁`-valued
function. -/
abbrev Model (X : Type) : Type := Multiplicative ℤ × (X → ZMod 11)

/-- `f^*` in the function-level model. -/
def modelPull {X Y : Type} (f : X ⟶ Y) : Model Y →* Model X :=
  (MonoidHom.id _).prodMap (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ZMod 11) (f x))

/-- The shift `[n]`, `ofAdd d ↦ ofAdd (d − n)`. -/
def modelShift (X : Type) : ShiftMkCore (Discrete (Model X)) ℤ where
  F n := Discrete.functor fun p => ⟨(Multiplicative.ofAdd (-n) * p.1, p.2)⟩
  zero := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(0 : ℤ)) * p.as.1 = p.as.1 by
      simp only [neg_zero, ofAdd_zero, one_mul]) rfl))
  add n m := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(n + m)) * p.as.1 =
        Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * p.as.1) by
      rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The function-level model of a sheaf formalism on `Type`, `f_!` summing over
fibres. -/
def model : ShriekSheafFormalism (Type) where
  D X := Discrete (Model X)
  hasShift X := hasShiftMk _ _ (modelShift X)
  pull f := Discrete.monoidalFunctor (modelPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by
      simp only [id_apply, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff,
        finsum_cond_eq_left, Prod.mk.eta, Discrete.functor_obj_eq_as, Discrete.mk_as,
        Functor.id_obj])))

/-- The function-level model has at most one morphism between two objects. -/
instance (X : Type) (K K' : model.D X) : Subsingleton (K ⟶ K') :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

/-- The product of countably many groups of order two, with the product topology. -/
abbrev Gal : Type := Multiplicative (ℕ → ZMod 2)

/-- The subgroup of `Gal` where the `n`-th component vanishes for `2n - 1 < v`. -/
def galFiltration (v : ℝ) : Subgroup Gal where
  carrier := {g | ∀ n : ℕ, (2 * n - 1 : ℝ) < v → g.toAdd n = 0}
  one_mem' _ _ := rfl
  mul_mem' hg hh n hn := (congrArg₂ (· + ·) (hg n hn) (hh n hn)).trans (add_zero 0)
  inv_mem' hg n hn := (congrArg Neg.neg (hg n hn)).trans neg_zero

/-- The Galois group of the compositum of all quadratic extensions of `𝔽₂((t))`. The `n`-th
component is, for `n ≥ 1`, the action on a root of `y² + y = t^{-(2n-1)}`, which breaks at `2n - 1`,
and for `n = 0` the action on the unramified extension. -/
def galoisGroup : LocalGaloisGroup.{0} where
  G := Gal
  p := 2
  prime := Nat.prime_two
  ramification := galFiltration
  antitone _ _ hvw _ hg n hn := hg n (hn.trans_le hvw)
  isClosed v := by
    rw [show (galFiltration v : Set Gal) =
      ⋂ (n : ℕ) (_ : (2 * n - 1 : ℝ) < v), {g | g.toAdd n = 0} from Set.ext fun g => by
        simp only [Set.mem_iInter]; rfl]
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply n).comp continuous_toAdd) continuous_const
  normal _ := inferInstance
  leftContinuous v _ := by
    refine le_antisymm (le_iInf fun w _ hg n hn => hg n (hn.trans w.2)) fun g hg n hn => ?_
    exact (Subgroup.mem_iInf.1 hg ⟨((2 * n - 1 : ℝ) + v) / 2, Set.mem_Iio.2 (by linarith)⟩) n
      (by linarith)
  separated := eq_bot_iff.2 fun g hg => Subgroup.mem_bot.2 (funext fun n =>
    Subgroup.mem_iInf.1 hg (2 * n) n (by linarith))
  isProP g _ U _ h1 := ⟨1, by
    rw [show g ^ 2 ^ 1 = 1 from funext fun n =>
      (by decide : ∀ x : ZMod 2, 2 ^ 1 • x = 0) (g.toAdd n)]
    exact h1⟩

/-- The elements of `Gal` with finitely many nonzero components, a countable dense
subgroup. -/
abbrev DenseGal : Type := Multiplicative (ℕ →₀ ZMod 2)

/-- The inclusion of `DenseGal` in `Gal`. -/
def denseGal : DenseGal →* Gal := AddMonoidHom.toMultiplicative Finsupp.coeFnAddHom

/-- `DenseGal` is dense in `Gal`: a sequence is the limit of its truncations. -/
lemma denseRange_denseGal : DenseRange denseGal := fun g =>
  mem_closure_of_tendsto (b := Filter.atTop)
    (f := fun N : ℕ => denseGal (.ofAdd (.onFinset (.range N)
      (fun n => if n < N then g.toAdd n else 0)
      fun n hn => Finset.mem_range.2 (by by_contra h; exact hn (if_neg h)))))
    (tendsto_pi_nhds.2 fun n => tendsto_nhds_of_eventually_eq
      ((Filter.eventually_gt_atTop n).mono fun _ hN => if_pos hN))
    (Filter.Eventually.of_forall fun _ => ⟨_, rfl⟩)

/-- `Rep_{ℚ₃}(DenseGal)` with morphisms lifted to `Type 1`, monoidal by transport. -/
abbrev RepLift : Type 1 :=
  Monoidal.Transported (ULiftHom.equiv : FDRep ℚ_[3] DenseGal ≌ ULiftHom.{1} (FDRep ℚ_[3] DenseGal))

/-- The shift of `D₀(X) × Rep_{ℚ₃}(DenseGal)`, that of `D₀(X)` on the first factor. -/
def repShift (X : Type) : ShiftMkCore (model.D X × RepLift) ℤ where
  F n := (shiftFunctor (model.D X) n).prod (𝟭 _)
  zero := NatIso.prod (shiftFunctorZero _ ℤ) (Iso.refl _)
  add n m := NatIso.prod (shiftFunctorAdd _ n m) (Iso.refl _)
  assoc_hom_app _ _ _ _ := Prod.ext (Subsingleton.elim _ _) (by
    simp only [Functor.prod_obj, Functor.id_obj, Functor.comp_obj, NatIso.prod_hom, Iso.refl_hom,
      Functor.prod_map, NatTrans.prod_app_fst, NatTrans.prod_app_snd, NatTrans.id_app,
      Functor.id_map, prod_comp, Category.comp_id, eqToHom_fst, eqToHom_snd, eqToHom_refl])
  zero_add_hom_app _ _ := Prod.ext (Subsingleton.elim _ _) (by
    simp only [Functor.prod_obj, Functor.id_obj, Functor.comp_obj, NatIso.prod_hom, Iso.refl_hom,
      NatTrans.prod_app_snd, NatTrans.id_app, NatIso.prod_inv, Iso.refl_inv, Functor.prod_map,
      NatTrans.prod_app_fst, Functor.id_map, prod_comp, eqToHom_fst, eqToHom_snd, eqToHom_refl,
      Category.comp_id])
  add_zero_hom_app _ _ := Prod.ext (Subsingleton.elim _ _) (by
    simp only [Functor.prod_obj, Functor.id_obj, Functor.comp_obj, NatIso.prod_hom, Iso.refl_hom,
      NatTrans.prod_app_snd, NatTrans.id_app, NatIso.prod_inv, Iso.refl_inv, prod_comp,
      eqToHom_fst, NatTrans.prod_app_fst, eqToHom_snd, eqToHom_refl, Category.comp_id])

/-- The model `D(X) = D₀(X) × Rep_{ℚ₃}(DenseGal)`; `f^*` and `f_!` are those of `D₀` on the
first factor and the identity on the second. -/
def repModel : ShriekSheafFormalism.{1} (Type) where
  D X := model.D X × RepLift
  hasShift X := hasShiftMk _ _ (repShift X)
  pull f := (model.pull f).prod (𝟭 _)
  pushShriek f := (model.pushShriek f).prod (𝟭 _)
  pullId X := NatIso.prod (model.pullId X) (Iso.refl _)
  pullComp f g := NatIso.prod (model.pullComp f g) (Iso.refl _)
  pushShriekId X := NatIso.prod (model.pushShriekId X) (Iso.refl _)

/-- A fibre sum over an injective map at a point of its image. -/
lemma finsum_fibre_eq {X Y : Type} {f : X → Y} (hf : Function.Injective f) (φ : X → ZMod 11)
    {a : X} {y : Y} (h : f a = y) : ∑ᶠ z ∈ {z | f z = y}, φ z = φ a := by
  subst h
  rw [show {z | f z = f a} = {a} from Set.ext fun z => ⟨fun hz => hf hz, fun hz => congrArg f hz⟩]
  exact finsum_mem_singleton

/-- A fibre sum off the image is `0`. -/
lemma finsum_fibre_eq_zero {X Y : Type} (f : X → Y) (φ : X → ZMod 11) {y : Y}
    (h : ∀ z, f z ≠ y) : ∑ᶠ z ∈ {z | f z = y}, φ z = 0 := by
  rw [show {z | f z = y} = (∅ : Set X) from Set.eq_empty_of_forall_notMem h]
  exact finsum_mem_empty

/-- `5` is prime. -/
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `𝔽₅`. -/
abbrev F5 : Type := ZMod 5

/-- `𝔽₅^×`, the generic point of the model trait. -/
abbrev Eta : Type := {x : F5 // x ≠ 0}

/-- `ψ(x) = 3^x`, a nontrivial character `𝔽₅ → 𝔽₁₁^×` (`3^5 = 1` in `𝔽₁₁`). -/
def psi (x : F5) : ZMod 11 := 3 ^ x.val

/-- `L_ψ` on `𝔸¹ = 𝔽₅` in the model, `ℚ` on the second factor. -/
def psiSheaf : repModel.NontrivialCharacterSheaf F5 where
  obj := ((⟨(1, psi)⟩ : Discrete _), 𝟙_ RepLift)
  addIso := Iso.prod (eqToIso (Discrete.ext (Prod.ext (mul_one 1).symm (funext fun p =>
    (by decide : ∀ a b : F5, psi (a + b) = psi a * psi b) p.1 p.2)))) (λ_ _).symm
  zeroIso := Iso.prod (eqToIso (Discrete.ext (Prod.ext rfl (funext fun _ => rfl)))) (Iso.refl _)
  nontrivial := ⟨fun e => by
    have h := congrFun (congrArg _root_.Prod.snd (Discrete.eq_of_hom e.hom.1)) 1
    change psi 1 = 1 at h
    exact absurd h (by decide)⟩

/-- `V ↦ V` from `Rep_{ℚ₃}(DenseGal)` to `RepLift`. -/
abbrev repLift : FDRep ℚ_[3] DenseGal ≌ RepLift :=
  Monoidal.equivalenceTransported
    (ULiftHom.equiv : FDRep ℚ_[3] DenseGal ≌ ULiftHom.{1} (FDRep ℚ_[3] DenseGal))

/-- A continuous `Gal`-module `V` as the sheaf `(1_η, V)` on `η = 𝔽₅^×`, `V` restricted to
`DenseGal`. -/
def traitSheaf : LAdicRep 3 Gal ⥤ repModel.D Eta :=
  ((Functor.const _).obj (⟨(1, fun _ => 1)⟩ : Discrete (Model Eta))).prod'
    (restrictDense ℚ_[3] denseGal ⋙ repLift.functor)

/-- `V ↦ (1_η, V)` is fully faithful, as `DenseGal` is dense and the `V` are continuous. -/
def traitSheafFullyFaithful : traitSheaf.FullyFaithful :=
  let Φ := (restrictDenseFullyFaithful ℚ_[3] denseGal denseRange_denseGal).comp
    repLift.fullyFaithfulFunctor
  { preimage := fun f => Φ.preimage f.2
    map_preimage := fun f => Prod.ext (Subsingleton.elim _ _) (Φ.map_preimage f.2)
    preimage_map := fun _ => Φ.preimage_map _ }

/-- The model trait `𝔽₅ ⊃ 𝔽₅^×`, `π = id`, `π⁻¹ = π³`, with a profinite Galois group that is not
discrete, and `V ↦ (1_η, V)` on `η` for continuous `V` (fully faithful): a henselian trait over
`𝔽_p` with its uniformiser in the function-level model. -/
abbrev trait : UniformizedTrait repModel F5 ℚ_[3] where
  T := F5
  η := Eta
  j := ↾Subtype.val
  π := 𝟙 _
  t := ↾fun _ => 0
  t_π := by ext; rfl
  πInv := ↾fun x => x.1 ^ 3
  mul_inv := by
    ext ⟨x, hx⟩; exact (by decide : ∀ x : F5, x ≠ 0 → x * x ^ 3 = 1) x hx
  𝒢 := galoisGroup
  sheaf := traitSheaf
  fullyFaithful := traitSheafFullyFaithful

/-- The Galois group of the model trait is not trivial.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem exists_ne_one : ∃ g : trait.𝒢.G, g ≠ 1 :=
  ⟨.ofAdd fun _ => 1, fun h => absurd (congrFun (congrArg Multiplicative.toAdd h) 0)
    (by decide : ¬ (1 : ZMod 2) = 0)⟩

/-- The sheaves on `η` in the model are told apart, up to isomorphism, by a real number. -/
lemma exists_real_invariant_sheaf :
    ∃ c : repModel.D trait.η → ℝ, ∀ K K', c K = c K' → Nonempty (K ≅ K') := by
  have h3 : Cardinal.mk ℚ_[3] ≤ .continuum := by
    refine Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans ?_)
    rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.mkRat]
    exact (Cardinal.power_self_eq le_rfl).le
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  have hc : Cardinal.mk (Model Eta × ℝ) ≤ Cardinal.mk ℝ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real]
    exact (mul_le_mul' Cardinal.mk_le_aleph0 le_rfl).trans
      Cardinal.aleph0_mul_continuum.le
  obtain ⟨i⟩ := hc
  have : Countable DenseGal := inferInstanceAs (Countable (ℕ →₀ ZMod 2))
  obtain ⟨c, hc⟩ := exists_real_invariant ℚ_[3] DenseGal h3
  refine ⟨fun K => i (K.1.as, c (repLift.inverse.obj K.2)), fun K K' h => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (i.injective h)
  obtain ⟨e⟩ := hc _ _ h2
  exact ⟨Iso.prod (eqToIso (Discrete.ext h1)) (repLift.fullyFaithfulInverse.preimageIso e)⟩

/-- The sheaves on `η` need not be as many as the `G`-modules without continuity. There is a trait
whose group is a product of countably many groups of order two and whose sheaves on `η` are told
apart, up to isomorphism, by a real number; so it is for `ℓ`-adic sheaves on `Spec 𝔽₂((t))`.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem exists_trait_real_invariant :
    ∃ (F : ShriekSheafFormalism.{1} Type) (A : Type) (_ : AddMonObj A) (_ : MonObj A)
      (P : UniformizedTrait F A ℚ_[3]), Nonempty (P.𝒢.G ≃* Multiplicative (ℕ → ZMod 2)) ∧
      ∃ c : F.D P.η → ℝ, ∀ K K', c K = c K' → Nonempty (K ≅ K') :=
  ⟨repModel, F5, _, _, trait, ⟨MulEquiv.refl _⟩, exists_real_invariant_sheaf⟩

/-- The Galois group of the model trait has a finite-dimensional module that is not continuous: it
has no sheaf on `η`.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem exists_not_isContinuousLinear :
    ∃ V : FDRep ℚ_[3] trait.𝒢.G, ¬ Representation.IsContinuousLinear V.ρ := by
  by_contra! h
  obtain ⟨c, hc⟩ := exists_real_invariant_sheaf
  let P : ObjectProperty (FDRep ℚ_[3] Gal) := fun V => Representation.IsContinuousLinear V.ρ
  have hΦ : (P.lift (𝟭 _) h).FullyFaithful := { preimage := fun f => f.hom }
  exact (isEmpty_fullyFaithful_of_real_invariant two_ne_zero (MulEquiv.refl _) c hc
    (P.lift (𝟭 _) h ⋙ traitSheaf)).false (hΦ.comp traitSheafFullyFaithful)

/-- `V ↦ V_!` is faithful in the model: distinct `G`-maps have distinct extensions by zero.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem extendByZero_map_injective (V W : LAdicRep 3 Gal) :
    Function.Injective (trait.extendByZero.map (X := V) (Y := W)) := fun f g h => by
  have h1 := congrArg (fun φ : trait.extendByZero.obj V ⟶ trait.extendByZero.obj W => φ.2) h
  have h2 : (trait.sheaf.map f).2 = (trait.sheaf.map g).2 := h1
  exact trait.fullyFaithful.map_injective (Prod.ext (Subsingleton.elim _ _) h2)

/-- In the model, `π⁻¹` is the inverse of `π` on `η`, which in `𝔽₅^×` is `π³`.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem UniformizedTrait.πInv_eq (P : UniformizedTrait repModel F5 ℚ_[3]) (x : P.η) :
    P.πInv x = P.π (P.j x) ^ 3 := by
  have h : P.π (P.j x) * P.πInv x = 1 := ConcreteCategory.congr_hom P.mul_inv x
  exact (by decide : ∀ a b : F5, a * b = 1 → b = a ^ 3) _ _ h

/-- In the model, a uniformiser does not vanish at the generic point.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem UniformizedTrait.π_ne_zero (P : UniformizedTrait repModel F5 ℚ_[3]) (x : P.η) :
    P.π (P.j x) ≠ 0 := fun h0 => by
  have h : P.π (P.j x) * P.πInv x = 1 := ConcreteCategory.congr_hom P.mul_inv x
  exact (by decide : ∀ a b : F5, a * b = 1 → a ≠ 0) _ _ h h0

/-- `V_!` is a sheaf in degree `0` vanishing at the closed point.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem extendByZero_closedPoint (V : LAdicRep 3 Gal) :
    (trait.extendByZero.obj V).1.as.1 = 1 ∧ (trait.extendByZero.obj V).1.as.2 (0 : F5) = 0 :=
  ⟨rfl, finsum_fibre_eq_zero (fun z : Eta => z.1) _ fun z h => z.2 h⟩

/-- `t^*(V_!) = 0`: in the model, `V_!` pulled back along the closed point `t` of any uniformised
trait has value `0` (`π(t) = 0`, while `π` does not vanish on `η`).
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem UniformizedTrait.pull_t_extendByZero (P : UniformizedTrait repModel F5 ℚ_[3])
    (V : LAdicRep 3 P.𝒢.G) :
    ((repModel.pull P.t).obj (P.extendByZero.obj V)).1.as.2 PUnit.unit = 0 :=
  finsum_fibre_eq_zero P.j _ fun z h => UniformizedTrait.π_ne_zero P z (by
    rw [h]; exact ConcreteCategory.congr_hom P.t_π PUnit.unit)

/-- A global point of `T` at which `π` does not vanish is refused as the closed point: in the
model every uniformised trait has `π(t) = 0`.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem UniformizedTrait.ne_t_of_π_ne_zero (P : UniformizedTrait repModel F5 ℚ_[3])
    (s : 𝟙_ (Type) ⟶ P.T) (hs : P.π (s PUnit.unit) ≠ 0) : s ≠ P.t := fun h => by
  subst h
  exact hs (ConcreteCategory.congr_hom P.t_π PUnit.unit)

/-- `V_!(x) = 1` off the closed point. -/
lemma extendByZero_apply (V : LAdicRep 3 Gal) (x : F5) (hx : x ≠ 0) :
    (trait.extendByZero.obj V).1.as.2 x = 1 :=
  finsum_fibre_eq (f := fun z : Eta => z.1) Subtype.val_injective _ (a := ⟨x, hx⟩) rfl

/-- `j^*(V_!) = V`: extension by zero restricts back to `V` on `η`.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem pull_extendByZero (V : LAdicRep 3 Gal) :
    (repModel.pull trait.j).obj (trait.extendByZero.obj V) = trait.sheaf.obj V :=
  Prod.ext (Discrete.ext (Prod.ext rfl (funext fun x => extendByZero_apply V x.1 x.2))) rfl

/-- `ℒ(π/π')(2, 2') = ψ(1) = 3` (not `ψ(ππ') = ψ(4)`) and `ℒ(π/π')(2, 0') = 0`.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem kernelZeroInfty_apply :
    (trait.kernelZeroInfty trait psiSheaf).1.as.2 ((2 : F5), (2 : F5)) = 3 ∧
      (trait.kernelZeroInfty trait psiSheaf).1.as.2 ((2 : F5), (0 : F5)) = 0 := by
  refine ⟨(finsum_fibre_eq (f := fun z : F5 × Eta => (z.1, z.2.1))
    (fun a b h => Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)) _
    (a := (2, ⟨2, by decide⟩)) rfl).trans ?_,
    finsum_fibre_eq_zero (fun z : F5 × Eta => (z.1, z.2.1)) _
      fun z h => z.2.2 (Prod.ext_iff.1 h).2⟩
  change psi (2 * 2 ^ 3) = 3
  decide

/-- `ℒ(π'/π)(2, 2') = ψ(1) = 3`, `ℒ(π'/π)(2, 0') = ψ(0) = 1` and `ℒ(π'/π)(0, 2') = 0`.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem kernelInftyZero_apply :
    (trait.kernelInftyZero trait psiSheaf).1.as.2 ((2 : F5), (2 : F5)) = 3 ∧
      (trait.kernelInftyZero trait psiSheaf).1.as.2 ((2 : F5), (0 : F5)) = 1 ∧
      (trait.kernelInftyZero trait psiSheaf).1.as.2 ((0 : F5), (2 : F5)) = 0 := by
  have hi : Function.Injective fun z : Eta × F5 => (z.1.1, z.2) :=
    fun a b h => Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  refine ⟨(finsum_fibre_eq hi _ (a := (⟨2, by decide⟩, 2)) rfl).trans ?_,
    (finsum_fibre_eq hi _ (a := (⟨2, by decide⟩, 0)) rfl).trans ?_,
    finsum_fibre_eq_zero (fun z : Eta × F5 => (z.1.1, z.2)) _
      fun z h => z.1.2 (Prod.ext_iff.1 h).1⟩
  · change psi (2 * 2 ^ 3) = 3
    decide
  · change psi (0 * 2 ^ 3) = 1
    decide

/-- `ℒ(1/ππ')(1, 2') = ψ(3) = 5` (not `ψ(ππ') = ψ(2)`), and `0` off `η ×_k η'`.
Catalogue: rt-def-setup-local-fourier-transforms-pair-henselian-traits-local-k. -/
theorem kernelInftyInfty_apply :
    (trait.kernelInftyInfty trait psiSheaf).1.as.2 ((1 : F5), (2 : F5)) = 5 ∧
      (trait.kernelInftyInfty trait psiSheaf).1.as.2 ((2 : F5), (0 : F5)) = 0 := by
  refine ⟨(finsum_fibre_eq (f := fun z : Eta × Eta => (z.1.1, z.2.1))
    (fun a b h => Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Subtype.ext (Prod.ext_iff.1 h).2))
    _ (a := (⟨1, by decide⟩, ⟨2, by decide⟩)) rfl).trans ?_,
    finsum_fibre_eq_zero (fun z : Eta × Eta => (z.1.1, z.2.1)) _
      fun z h => z.2.2 (Prod.ext_iff.1 h).2⟩
  change psi (1 ^ 3 * 2 ^ 3) = 5
  decide

/-- `x ↦ −x` is the automorphism `a` of the model trait: `π(a(x)) + π(x) = 0`.
Catalogue: rt-def-laumon-s-local-fourier-transform. -/
theorem isNegation_neg : trait.IsNegation (↾fun x => -x) :=
  ⟨⟨↾fun x => -x, by ext x; exact neg_neg x, by ext x; exact neg_neg x⟩,
    by ext x; exact neg_add_cancel x⟩

/-- The identity is not `a` (`1 + 1 ≠ 0` in `𝔽₅`).
Catalogue: rt-def-laumon-s-local-fourier-transform. -/
theorem not_isNegation_id : ¬ trait.IsNegation (𝟙 _) := fun h => by
  have h1 := ConcreteCategory.congr_hom h.2 (1 : F5)
  change (1 : F5) + 1 = 0 at h1
  exact absurd h1 (by decide)

/-- A trait of the model with a non-injective uniformiser, `T = 𝔽₅ × {0, 1}`,
`π(x, i) = x`, `η = 𝔽₅^×` at `i = 0`. -/
abbrev fatTrait : UniformizedTrait repModel F5 ℚ_[3] where
  T := F5 × Fin 2
  η := Eta
  j := ↾fun x => (x.1, 0)
  π := ↾_root_.Prod.fst
  t := ↾fun _ => (0, 0)
  t_π := by ext; rfl
  πInv := ↾fun x => x.1 ^ 3
  mul_inv := by
    ext ⟨x, hx⟩; exact (by decide : ∀ x : F5, x ≠ 0 → x * x ^ 3 = 1) x hx
  𝒢 := galoisGroup
  sheaf := traitSheaf
  fullyFaithful := traitSheafFullyFaithful

/-- The non-invertible endomorphism `(x, i) ↦ (−x, 0)` of `fatTrait`. -/
def squash : fatTrait.T ⟶ fatTrait.T := ↾fun p => (-p.1, 0)

/-- A non-invertible `a` with `π ∘ a + π = 0` is refused: `(x, i) ↦ (−x, 0)` on `fatTrait`
negates `π` but is not the automorphism `a`.
Catalogue: rt-def-laumon-s-local-fourier-transform. -/
theorem not_isNegation_squash :
    lift (squash ≫ fatTrait.π) fatTrait.π ≫ AddMonObj.add (X := F5) =
        toUnit fatTrait.T ≫ AddMonObj.zero (X := F5) ∧ ¬ fatTrait.IsNegation squash := by
  refine ⟨by ext p; exact neg_add_cancel p.1, fun h => ?_⟩
  have : IsIso squash := h.1
  have hm := (ConcreteCategory.bijective_of_isIso squash).1
  have := hm (a₁ := ((0 : F5), (1 : Fin 2))) (a₂ := ((0 : F5), (0 : Fin 2))) rfl
  exact absurd (congrArg _root_.Prod.snd this) (by decide)

end CategoryTheory.ShriekSheafFormalism.LocalFourierModel
