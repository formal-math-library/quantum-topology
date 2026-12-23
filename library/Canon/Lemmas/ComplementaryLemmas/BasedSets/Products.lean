import Canon.Lemmas.StableHomotopy.BasedSets
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GroupWithZero.Hom

/-!
# Products in monoids with zero, as maps of based sets

A monoid with zero `R` is a based set with a product `R ∧ R → R`, and a map of based sets `M → R`
gives maps `Mⁿ → R`, the products of `n` factors.

## Main definitions

* `ComplementaryLemmas.BasedSets.prodMap`: the products of `n` factors.

## Main results

* `ComplementaryLemmas.BasedSets.concat_prodMap`: the products over a concatenation of words are the
  products of the products.
-/

open CategoryTheory BasedSetModel

noncomputable section

namespace ComplementaryLemmas.BasedSets

variable {L M N P : Alg} {R S : Type} [MonoidWithZero R] [MonoidWithZero S]

variable (R) in
/-- The product `R ∧ R → R` of a monoid with zero. -/
def mul : smObj (mkAlg R 0) (mkAlg R 0) ⟶ mkAlg R 0 := opMul 0 (· * ·)

theorem fn_mul (a b : R) :
    fn (mul R) (pair (ofCar (M := mkAlg R 0) a) (ofCar (M := mkAlg R 0) b)) = a * b :=
  mulPt_opMul 0 _ zero_mul mul_zero a b

/-- The value of a map `f ∧ g`, followed by the product, is `f(a) g(b)`. -/
theorem fn_smMap_mul (f : M ⟶ mkAlg R 0) (g : N ⟶ mkAlg R 0) (a : Pt M) (b : Pt N) :
    fn (smMap f g ≫ mul R) (some (a, b)) = fn f a.1 * fn g b.1 := by
  rw [fn_comp, ← pair_ofCar_val, fn_smMap_pair]
  exact fn_mul _ _

/-- Maps out of a smash product are equal if they have the same values at the pairs of points. -/
theorem smash_ext {f g : smObj M N ⟶ P} (h : ∀ a b, fn f (some (a, b)) = fn g (some (a, b))) :
    f = g := hom_ext' fun x => by
  rcases x with _ | ⟨a, b⟩
  · exact (fn_none f).trans (fn_none g).symm
  · exact h a b

/-- The products `f x₁ ⋯ f xₙ`, as a map `Mⁿ → R`. -/
def prodMap (f : M ⟶ mkAlg R 0) (n : ℕ) : pwObj n M ⟶ mkAlg R 0 :=
  toMk _ (fun x => x.elim 0 fun v => (List.ofFn fun i => fn f (v i).1).prod) rfl

theorem fn_prodMap (f : M ⟶ mkAlg R 0) (n : ℕ) (v : Fin n → Pt M) :
    fn (prodMap f n) (some v) = (List.ofFn fun i => fn f (v i).1).prod :=
  rfl

theorem pwMap_prodMap (g : L ⟶ M) (f : M ⟶ mkAlg R 0) (n : ℕ) :
    pwMap n g ≫ prodMap f n = prodMap (g ≫ f) n := hom_ext' fun x => by
  rcases x with _ | v
  · rfl
  · rw [fn_comp, fn_pwMap, Option.bind_some]
    rcases allSome_cases fun i => fo g (v i) with ⟨u, hu⟩ | ⟨i, hi⟩
    · rw [hu, allSome_some, fn_prodMap, fn_prodMap]
      exact congrArg (fun w => (List.ofFn w).prod) (funext fun i => congrArg (fn f)
        ((congrArg toCar (congrFun hu i)).symm.trans (toCar_fo g (v i))))
    · rw [allSome_eq_none _ i hi]
      refine (fn_base _).trans (List.prod_eq_zero ?_).symm
      exact (List.mem_ofFn' _ _).2 ⟨i, (congrArg (fn f) ((toCar_fo g (v i)).symm.trans
        (congrArg toCar hi))).trans (fn_base f)⟩

/-- A product of `n + 2` factors is one of `n + 1` factors times the last factor. -/
theorem powerSucc_prodMap (f : M ⟶ mkAlg R 0) (n : ℕ) :
    (powerSucc n M).hom ≫ smMap (prodMap f (n + 1)) f ≫ mul R = prodMap f (n + 2) :=
  hom_ext' fun x => by
  rcases x with _ | v
  · rfl
  · refine (fn_smMap_mul (M := pwObj (n + 1) M) _ f
      ⟨some (Fin.init v), Option.some_ne_none _⟩ (v (Fin.last _))).trans ?_
    rw [fn_prodMap, fn_prodMap, List.ofFn_succ' (n := n + 1), List.prod_concat]
    rfl

theorem powerOne_prodMap (f : M ⟶ mkAlg R 0) : powerOneHom M ≫ f = prodMap f 1 :=
  hom_ext' fun x => by
  rcases x with _ | v
  · exact fn_base f
  · exact (List.prod_singleton (x := fn f (v 0).1)).symm

theorem powerOneInv_prodMap (f : M ⟶ mkAlg R 0) : powerOneInv M ≫ prodMap f 1 = f := by
  rw [← powerOne_prodMap, ← Category.assoc]
  exact (congrArg (· ≫ f) (powerOne.inv_hom_id_app M)).trans (Category.id_comp f)

/-- The product of no factors is the unit. -/
theorem powerZero_inv_prodMap (f : M ⟶ mkAlg R 0) :
    powerZero.inv.app M ≫ prodMap f 0 = toMk sphere (fun x => x.elim 0 fun _ => 1) rfl :=
  hom_ext' fun x => by cases x <;> rfl

theorem smMap_smMap_mul (g : L ⟶ M) (h : P ⟶ N) (f : M ⟶ mkAlg R 0) (f' : N ⟶ mkAlg R 0) :
    smMap g h ≫ smMap f f' ≫ mul R = smMap (g ≫ f) (h ≫ f') ≫ mul R := by
  rw [← Category.assoc, ← smMap_comp]

/-- The products of two factors. -/
theorem smMap_powerSucc_inv_prodMap (f : M ⟶ mkAlg R 0) :
    smMap (powerOneInv M) (𝟙 M) ≫ (powerSucc 0 M).inv ≫ prodMap f 2 = smMap f f ≫ mul R := by
  rw [← powerSucc_prodMap, Iso.inv_hom_id_assoc, smMap_smMap_mul, powerOneInv_prodMap,
    Category.id_comp]

/-- The product is associative. -/
theorem assoc_mul (f : L ⟶ mkAlg R 0) (g : M ⟶ mkAlg R 0) (h : N ⟶ mkAlg R 0) :
    (assocIso L M N).hom ≫ smMap f (smMap g h ≫ mul R) ≫ mul R =
      smMap (smMap f g ≫ mul R) h ≫ mul R := smash_ext fun x c => by
  obtain ⟨_ | ⟨a, b⟩, hx⟩ := x
  · exact absurd rfl hx
  · refine (fn_smMap_mul (N := smObj M N) f _ a ⟨some (b, c), Option.some_ne_none _⟩).trans ?_
    refine (congrArg (fn f a.1 * ·) (fn_smMap_mul g h b c)).trans ?_
    refine Eq.trans ?_ (fn_smMap_mul (M := smObj L M) _ h ⟨some (a, b), hx⟩ c).symm
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * fn h c.1) (fn_smMap_mul f g a b).symm)

/-- The products over a concatenation of words are the products of the products. -/
theorem concat_prodMap (c : ∀ a b, smObj (pwObj a M) (pwObj b M) ⟶ pwObj (a + b) M)
    (h₀ : ∀ a, c a 0 =
      smMap (𝟙 _) (powerZero.hom.app M) ≫ (braidIso _ _).hom ≫ unitMapApp (pwObj a M))
    (h₁ : c 0 1 = smMap (powerZero.hom.app M) (𝟙 _) ≫ unitMapApp (pwObj 1 M))
    (h₂ : ∀ a, c (a + 1) 1 = smMap (𝟙 _) (powerOneHom M) ≫ (powerSucc a M).inv)
    (h₃ : ∀ a b, c a (b + 2) = smMap (𝟙 _) (powerSucc b M).hom ≫ (assocIso _ _ _).inv ≫
      smMap (c a (b + 1)) (𝟙 M) ≫ (powerSucc (a + b) M).inv)
    (f : M ⟶ mkAlg R 0) :
    ∀ a b, c a b ≫ prodMap f (a + b) = smMap (prodMap f a) (prodMap f b) ≫ mul R
  | a, 0 => by
    rw [h₀]
    refine smash_ext fun x y => ?_
    obtain ⟨_ | v, hv⟩ := x
    · exact absurd rfl hv
    obtain ⟨_ | w, hw⟩ := y
    · exact absurd rfl hw
    refine Eq.trans ?_ (fn_smMap_mul (prodMap f a) (prodMap f 0) ⟨some v, hv⟩ ⟨some w, hw⟩).symm
    refine Eq.trans ?_ (mul_one _).symm
    change fn (prodMap f a) (toCar (((pair (fo (𝟙 (pwObj a M)) ⟨some v, hv⟩)
      (ofCar (M := sphere) (some ()))).map Prod.swap).map Prod.snd)) = _
    rw [fo_id, ofCar_mk_some]
    rfl
  | 0, 1 => by
    rw [h₁]
    refine smash_ext fun x y => ?_
    obtain ⟨_ | v, hv⟩ := x
    · exact absurd rfl hv
    obtain ⟨_ | w, hw⟩ := y
    · exact absurd rfl hw
    refine Eq.trans ?_ (fn_smMap_mul (prodMap f 0) (prodMap f 1) ⟨some v, hv⟩ ⟨some w, hw⟩).symm
    refine Eq.trans ?_ (one_mul _).symm
    change fn (prodMap f 1) (toCar ((pair (ofCar (M := sphere) (some ()))
      (fo (𝟙 (pwObj 1 M)) ⟨some w, hw⟩)).map Prod.snd)) = _
    rw [fo_id, ofCar_mk_some]
    rfl
  | a + 1, 1 => by
    rw [h₂, ← powerSucc_prodMap]
    refine (Category.assoc _ _ _).trans ?_
    rw [Iso.inv_hom_id_assoc, smMap_smMap_mul, powerOne_prodMap, Category.id_comp]
  | a, b + 2 => by
    have ih := concat_prodMap c h₀ h₁ h₂ h₃ f a (b + 1)
    rw [h₃]
    change (_ ≫ _ ≫ _ ≫ (powerSucc (a + b) M).inv) ≫ prodMap f (a + b + 2) = _
    rw [← powerSucc_prodMap, ← powerSucc_prodMap]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [smMap_smMap_mul, Category.id_comp]
    refine (congrArg (fun g => smMap _ _ ≫ (assocIso _ _ _).inv ≫ smMap g f ≫ mul R) ih).trans ?_
    rw [← assoc_mul, Iso.inv_hom_id_assoc, smMap_smMap_mul, Category.id_comp]

/-- The map of based sets of a homomorphism. -/
def ofHom (h : R →*₀ S) : mkAlg R 0 ⟶ mkAlg S 0 := toMk _ h (map_zero h)

theorem prodMap_ofHom (f : M ⟶ mkAlg R 0) (h : R →*₀ S) (n : ℕ) :
    prodMap f n ≫ ofHom h = prodMap (f ≫ ofHom h) n := hom_ext' fun x => by
  rcases x with _ | v
  · exact map_zero h
  · exact (map_list_prod h _).trans (congrArg List.prod List.map_ofFn)

end ComplementaryLemmas.BasedSets
