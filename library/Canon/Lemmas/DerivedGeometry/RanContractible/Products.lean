import Canon.DerivedGeometry.RanFunctor
import Canon.Lemmas.DerivedGeometry.RanContractible.Vanishing

/-!
# Constant families pass to tuples and to finite subsets

A natural family on pairs of points is, on the fibre over a point of the first factor, a natural
family with values twisted by the algebra of that point, so constant families pass to products
without any Künneth formula, hence to tuples and to the sets of their entries.

## Main results

* `DerivedGeometry.RanContractible.exists_eq_unit_of_pairing`: the case of pairs.
* `DerivedGeometry.RanContractible.hasConstantFamilies_finiteSubsets`: the case of finite subsets.
* `DerivedGeometry.RanContractible.union`: the union of two finite subsets, with its laws.
-/

universe u

open CategoryTheory Limits TensorProduct

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [Field k]

/-- `(A ⊗ B) ⊗ W = B ⊗ (A ⊗ W)`. -/
def swapAssoc (A B : Algebras k) (W : ModuleCat.{u + 1} k) :
    (coeff.obj W).obj (tensor A B) ≅ (coeff.obj ((coeff.obj W).obj A)).obj B :=
  ((TensorProduct.congr (TensorProduct.comm k A.1 B.1) (LinearEquiv.refl k W)).trans
    (TensorProduct.assoc k B.1 A.1 W)).toModuleIso

/-- `swapAssoc` is natural in both algebras. -/
theorem swapAssoc_naturality {A A' B B' : Algebras k} (f : A ⟶ A') (g : B ⟶ B')
    (W : ModuleCat.{u + 1} k) :
    (coeff.obj W).map (tensorMap f g) ≫ (swapAssoc A' B' W).hom =
      (swapAssoc A B W).hom ≫ (coeff.obj ((coeff.obj W).obj A)).map g ≫
        (coeff.map ((coeff.obj W).map f)).app B' := by
  refine ModuleCat.hom_ext <| TensorProduct.ext <| TensorProduct.ext ?_
  ext x b w
  rfl

/-- `unit` is natural in the module. -/
theorem unit_comp_coeffMap (A : Algebras k) {W W' : ModuleCat.{u + 1} k} (φ : W ⟶ W') :
    unit A W ≫ (coeff.map φ).app A = φ ≫ unit A W' := by
  ext w
  rfl

/-- The multiplication `A ⊗ A → A`. -/
def tensorMul (A : Algebras k) : tensor A A ⟶ A :=
  ObjectProperty.homMk (CommAlgCat.ofHom
    (Algebra.TensorProduct.productMap (AlgHom.id k A.1) (AlgHom.id k A.1)))

/-- The multiplication restricts to the identity on the first factor. -/
theorem tensorInl_mul (A : Algebras k) : tensorInl A A ≫ tensorMul A = 𝟙 A :=
  ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _))

/-- The multiplication restricts to the identity on the second factor. -/
theorem tensorInr_mul (A : Algebras k) : tensorInr A A ≫ tensorMul A = 𝟙 A :=
  ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _))

/-- The units of the two factors, swapped and multiplied, are the unit. -/
theorem unit_unit_swapAssoc_mul (A : Algebras k) (W : ModuleCat.{u + 1} k) :
    unit A W ≫ unit A ((coeff.obj W).obj A) ≫ (swapAssoc A A W).inv ≫
      (coeff.obj W).map (tensorMul A) = unit A W := by
  ext w
  exact congrArg (· ⊗ₜ[k] w) (mul_one (1 : A.1))

/-- If `G` and `H` have constant families then so has their image under a natural pairing. -/
theorem exists_eq_unit_of_pairing {G H K : Algebras k ⥤ Type u} (hG : HasConstantFamilies G)
    (hH : HasConstantFamilies H) (b₀ : Points H) [Nontrivial b₀.1.1]
    (m : ∀ A, G.obj A → H.obj A → K.obj A)
    (hm : ∀ {A B} (f : A ⟶ B) s t, K.map f (m A s t) = m B (G.map f s) (H.map f t))
    (Φ : ModuleCat.{u + 1} k ⥤ AddCommGrpCat.{u + 1}) [Φ.Additive] (W : ModuleCat.{u + 1} k)
    (q : ∀ a : Points K, Φ.obj ((coeff.obj W).obj a.1))
    (hq : ∀ {a a' : Points K} (f : a ⟶ a'), Φ.map ((coeff.obj W).map f.1) (q a) = q a') :
    ∃ c : Φ.obj W, ∀ A s t, q ⟨A, m A s t⟩ = Φ.map (unit A W) c := by
  let pt : Points G → Points H → Points K := fun a b => Functor.elementsMk K (tensor a.1 b.1)
    (m _ (G.map (tensorInl a.1 b.1) a.2) (H.map (tensorInr a.1 b.1) b.2))
  let r : ∀ (a : Points G) (b : Points H), Φ.obj ((coeff.obj ((coeff.obj W).obj a.1)).obj b.1) :=
    fun a b => Φ.map (swapAssoc a.1 b.1 W).hom (q (pt a b))
  have hr : ∀ {a a' : Points G} {b b' : Points H} (f : a ⟶ a') (g : b ⟶ b'),
      Φ.map ((coeff.obj ((coeff.obj W).obj a.1)).map g.1 ≫
        (coeff.map ((coeff.obj W).map f.1)).app b'.1) (r a b) = r a' b' := by
    intro a a' b b' f g
    let p : pt a b ⟶ pt a' b' :=
      ⟨tensorMap f.1 g.1, by
        change K.map (tensorMap f.1 g.1) (m _ _ _) = m _ _ _
        rw [hm, map_map_apply, map_map_apply, tensorInl_map, tensorInr_map, ← map_map_apply,
          ← map_map_apply, f.2, g.2]⟩
    refine Eq.trans ?_ (congrArg (Φ.map (swapAssoc a'.1 b'.1 W).hom) (hq p))
    change _ = Φ.map _ (Φ.map ((coeff.obj W).map (tensorMap f.1 g.1)) _)
    simp only [r, ← ConcreteCategory.comp_apply, ← Φ.map_comp, swapAssoc_naturality]
  choose c hc using fun a : Points G => hH Φ inferInstance ((coeff.obj W).obj a.1) (r a)
    fun {b b'} g => by
      have := hr (𝟙 a) g
      simpa [CategoryOfElements.id_val] using this
  obtain ⟨c₀, hc₀⟩ := hG Φ inferInstance W c fun {a a'} f => by
    refine constant_unique b₀ Φ ?_
    have h := hr f (𝟙 b₀)
    simp only [CategoryOfElements.id_val, CategoryTheory.Functor.map_id, Category.id_comp] at h
    rw [← hc a', ← h, hc a, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Φ.map_comp, ← Φ.map_comp, unit_comp_coeffMap]
  refine ⟨c₀, fun A s t => ?_⟩
  let a : Points G := ⟨A, s⟩
  let b : Points H := ⟨A, t⟩
  let p : pt a b ⟶ Functor.elementsMk K A (m A s t) := ⟨tensorMul A, by
    change K.map (tensorMul A) (m _ _ _) = m A s t
    rw [hm, map_map_apply, map_map_apply, tensorInl_mul, tensorInr_mul, Functor.map_id_apply,
      Functor.map_id_apply]⟩
  have h := congrArg (Φ.map (swapAssoc A A W).inv) ((hc a b).trans (congrArg _ (hc₀ a)))
  rw [← ConcreteCategory.comp_apply, ← Φ.map_comp, Iso.hom_inv_id, Φ.map_id] at h
  rw [← hq p]
  refine (congrArg (Φ.map ((coeff.obj W).map (tensorMul A))) h).trans ?_
  simp only [← ConcreteCategory.comp_apply, ← Φ.map_comp, Category.assoc, a, b,
    unit_unit_swapAssoc_mul]

variable (P : Algebras k ⥤ Type u)

/-- The tuples of `n + 1` points. -/
def tuples (n : ℕ) : Algebras k ⥤ Type u where
  obj A := Fin (n + 1) → P.obj A
  map f := ↾fun t i => P.map f (t i)
  map_id A := by ext t i; simp
  map_comp f g := by ext t i; simp

variable {P} (hP : HasConstantFamilies P) (p₀ : Points P) [Nontrivial p₀.1.1]

include hP p₀ in
/-- Tuples of points have constant families. -/
theorem hasConstantFamilies_tuples (n : ℕ) : HasConstantFamilies (tuples P n) := by
  induction n with
  | zero =>
    intro Φ hΦ W q hq
    let cst : Points P → Points (tuples P 0) := fun a =>
      Functor.elementsMk (tuples P 0) a.1 fun _ => a.2
    obtain ⟨c, hc⟩ := hP Φ hΦ W (fun a => q (cst a)) fun {a a'} f => by
      let g : cst a ⟶ cst a' := ⟨f.1, funext fun _ => f.2⟩
      exact hq g
    refine ⟨c, fun ⟨A, t⟩ => ?_⟩
    have ht : (fun _ => t 0) = t :=
      funext fun i => congrArg t (Subsingleton.elim (α := Fin 1) 0 i)
    exact (congrArg (fun t' => q ⟨A, t'⟩ = Φ.map (unit A W) c) ht).mp (hc ⟨A, t 0⟩)
  | succ n ih =>
    intro Φ hΦ W q hq
    obtain ⟨c, hc⟩ := exists_eq_unit_of_pairing (G := tuples P n) (H := P) (K := tuples P (n + 1))
      ih hP p₀ (fun A s t => Fin.cons t s)
      (fun f s t => funext fun i => by cases i using Fin.cases <;> rfl) Φ W q hq
    refine ⟨c, fun ⟨A, t⟩ => ?_⟩
    rw [← Fin.cons_self_tail t]
    exact hc A _ _

include hP p₀ in
/-- Non-empty finite subsets of points have constant families. -/
theorem hasConstantFamilies_finiteSubsets : HasConstantFamilies (finiteSubsets P) := by
  intro Φ hΦ W q hq
  let rng : ∀ n, Points (tuples P n) → Points (finiteSubsets P) := fun n a =>
    Functor.elementsMk (finiteSubsets P) a.1
      ⟨Set.range a.2, Set.finite_range _, Set.range_nonempty _⟩
  choose c hc using fun n => hasConstantFamilies_tuples hP p₀ n Φ hΦ W
    (fun a => q (rng n a)) fun {a a'} f => by
      let g : rng n a ⟶ rng n a' := ⟨f.1, Subtype.ext
        ((Set.range_comp (P.map f.1) a.2).symm.trans (congrArg Set.range f.2))⟩
      exact hq g
  let a₀ : Points (finiteSubsets P) := ⟨p₀.1, ⟨{p₀.2}, Set.finite_singleton _, ⟨_, rfl⟩⟩⟩
  have : Nontrivial a₀.1.1 := ‹Nontrivial p₀.1.1›
  have hcn : ∀ n, c n = c 0 := fun n => by
    refine constant_unique a₀ Φ ?_
    have h : ∀ m, q a₀ = Φ.map (unit p₀.1 W) (c m) := fun m =>
      (congrArg (fun T => q (Functor.elementsMk (finiteSubsets P) p₀.1 T) =
          Φ.map (unit p₀.1 W) (c m))
        (Subtype.ext (a1 := ⟨Set.range fun _ : Fin (m + 1) => p₀.2, Set.finite_range _,
          Set.range_nonempty _⟩) (a2 := a₀.2) Set.range_const)).mp
        (hc m ⟨p₀.1, fun _ => p₀.2⟩)
    exact (h n).symm.trans (h 0)
  refine ⟨c 0, fun ⟨A, T, hT, hne⟩ => ?_⟩
  obtain ⟨_ | n, t, rfl⟩ := hT.fin_embedding
  · exact absurd hne (by simp [Set.range_eq_empty])
  · rw [← hcn n]
    exact hc n ⟨A, (t : Fin (n + 1) → P.obj A)⟩

variable (P)

/-- The union of two non-empty finite subsets. -/
def union : pairs (finiteSubsets P) ⟶ finiteSubsets P where
  app A := ↾fun p : (finiteSubsets P).obj A × (finiteSubsets P).obj A =>
    ⟨p.1.1 ∪ p.2.1, p.1.2.1.union p.2.2.1, p.1.2.2.mono Set.subset_union_left⟩
  naturality A B f := by
    ext p
    exact Subtype.ext (Set.image_union (P.map f) _ _).symm

/-- The union is idempotent. -/
theorem union_idem :
    pairs.lift (finiteSubsets P) (𝟙 _) (𝟙 _) ≫ union P = 𝟙 (finiteSubsets P) := by
  ext A T
  exact Subtype.ext (Set.union_self _)

/-- The union is commutative. -/
theorem union_comm :
    pairs.lift (finiteSubsets P) (pairs.snd _) (pairs.fst _) ≫ union P = union P := by
  ext A T
  exact Subtype.ext (Set.union_comm _ _)

/-- The union is absorbing. -/
theorem union_absorb :
    pairs.lift (finiteSubsets P) (pairs.fst _) (union P) ≫ union P = union P := by
  ext A T
  exact Subtype.ext ((Set.union_assoc _ _ _).symm.trans (congrArg (· ∪ _) (Set.union_self _)))

end DerivedGeometry.RanContractible
