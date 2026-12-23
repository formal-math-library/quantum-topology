import Canon.AlgebraicTopology.FundamentalGroupoid.VanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Product
import Canon.Aliases.SpaceA

open CategoryTheory

noncomputable section

namespace FundamentalGroupoid.Sanity

variable {X : Type*} [TopologicalSpace X]

/-- Composition of path classes is concatenation, first `p` then `q`. Catches the opposite
convention `p ≫ q = q.trans p` (Mathlib's `FundamentalGroup` multiplication).
Catalogue: ht-def-fundamental-groupoid-3. -/
theorem comp_mk_eq {x y z : X} (p : Path x y) (q : Path y z) :
    fromPath (Path.Homotopic.Quotient.mk p) ≫ fromPath (Path.Homotopic.Quotient.mk q) =
      fromPath (Path.Homotopic.Quotient.mk (p.trans q)) :=
  rfl

/-- The identity of `x` in `Π(X)` is the class of the constant path. Catches identities taken
as some other loop (or a groupoid whose objects are not the points of `X`).
Catalogue: ht-def-fundamental-groupoid-3. -/
theorem id_mk_eq (x : X) :
    𝟙 (mk x) = fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) :=
  rfl

/-- Degenerate case: in `Π(point)` the vertex group `π₁(point)` is trivial, every two loops are
equal. Catches a carrier recording paths rather than homotopy classes of paths.
Catalogue: ht-def-fundamental-groupoid-3. -/
theorem subsingleton_end_unit : Subsingleton (mk () ⟶ mk ()) :=
  inferInstanceAs (Subsingleton (Path.Homotopic.Quotient () ()))

/-- `π₀` of `Π(X)` is the set of path components. There is a morphism `x ⟶ y` exactly
when `x` and `y` are joined by a path. Catches morphisms that are not built from paths.
Catalogue: ht-def-fundamental-groupoid-3. -/
theorem nonempty_hom_iff_joined (x y : X) : Nonempty (mk x ⟶ mk y) ↔ Joined x y :=
  ⟨fun ⟨p⟩ => Quotient.inductionOn (motive := fun _ => Joined x y) p fun q => ⟨q⟩,
    fun ⟨q⟩ => ⟨fromPath (Path.Homotopic.Quotient.mk q)⟩⟩

end FundamentalGroupoid.Sanity

namespace ContractibleSpace.Sanity

/-- The one-point space is contractible.
Catalogue: ht-def-contractible-space. -/
theorem contractibleSpace_unit : ContractibleSpace Unit := inferInstance

/-- A nonempty convex subset of `ℝ`, here `[0, 1]`, is contractible. Catches a notion
stronger than "homotopy equivalent to a point" (such as ⸢is a point⸣).
Catalogue: ht-def-contractible-space. -/
theorem contractibleSpace_Icc : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
  (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩

/-- Degenerate case: the empty space is not contractible. Catches ⸢id is nullhomotopic⸣
without nonemptiness, which the empty space satisfies vacuously.
Catalogue: ht-def-contractible-space. -/
theorem not_contractibleSpace_empty : ¬ ContractibleSpace Empty := by
  intro h
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Empty
  exact (e.invFun ()).elim

end ContractibleSpace.Sanity

namespace Subgroup.RetractingHom.Sanity

variable {G : Type*} [Group G]

/-- Degenerate case: `G` retracts onto `⊤` via the identity. Catches a definition requiring a
proper subgroup or a nontrivial kernel.
Catalogue: ht-def-retracting-homomorphism. -/
def retractTop : Subgroup.RetractingHom (⊤ : Subgroup G) where
  toMonoidHom := (Subgroup.topEquiv (G := G)).symm.toMonoidHom
  map_subgroup' h := by ext; rfl

/-- Degenerate case: `G` retracts onto the trivial subgroup `⊥` via the trivial map.
Catalogue: ht-def-retracting-homomorphism. -/
def retractBot : Subgroup.RetractingHom (⊥ : Subgroup G) where
  toMonoidHom := 1
  map_subgroup' _ := (Subsingleton.elim _ _)

/-- Characterisation: a retracting homomorphism is onto `H`. Catches a definition without the
condition `ρ|_H = id` (the trivial map `G → H` is then allowed and not onto).
Catalogue: ht-def-retracting-homomorphism. -/
theorem surjective {H : Subgroup G} (ρ : Subgroup.RetractingHom H) :
    Function.Surjective ρ.toMonoidHom :=
  fun h => ⟨h, ρ.map_subgroup' h⟩

/-- Non-instance: in a nontrivial group the trivial map onto `⊤` is not retracting. Catches a
definition dropping `map_subgroup'`.
Catalogue: ht-def-retracting-homomorphism. -/
theorem toMonoidHom_ne_one_top [Nontrivial G] (ρ : Subgroup.RetractingHom (⊤ : Subgroup G)) :
    ρ.toMonoidHom ≠ 1 := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have := ρ.map_subgroup' ⟨g, trivial⟩
  rw [show ρ.toFun = (ρ.toMonoidHom : G → (⊤ : Subgroup G)) from rfl, h] at this
  exact hg (congrArg Subtype.val this).symm

/-- Non-instance: `ℤ` does not retract onto `2ℤ` (written multiplicatively): `ρ(1)² = ρ(2) = 2`
forces `ρ(1) = 1 ∉ 2ℤ`. Catches a notion that only asks for a homomorphism onto `H`.
Catalogue: ht-def-retracting-homomorphism. -/
theorem isEmpty_two_mul :
    IsEmpty (Subgroup.RetractingHom
      (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))) := by
  refine ⟨fun ρ => ?_⟩
  set H := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
  have h2 := ρ.map_subgroup' ⟨Multiplicative.ofAdd 2, Subgroup.mem_zpowers _⟩
  have hsq : ((ρ.toMonoidHom (Multiplicative.ofAdd 1) : H) : Multiplicative ℤ) ^ 2 =
      Multiplicative.ofAdd 2 := by
    rw [← Subgroup.coe_pow, ← map_pow]
    exact congrArg Subtype.val h2
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ρ.toMonoidHom (Multiplicative.ofAdd 1)).2
  rw [← hk] at hsq
  have : 2 * (k * 2) = (2 : ℤ) := by
    simpa [← ofAdd_zsmul, ← ofAdd_nsmul] using congrArg Multiplicative.toAdd hsq
  omega

end Subgroup.RetractingHom.Sanity

namespace FundamentalGroupoid

/-- A retraction `r : X → A` (`r ∘ i = id`) gives a retracting homomorphism of
`π₁(X, a)`, the vertex group on `mk a ⟶ mk a`, onto the image of `i_*`. It is
`ρ = i_* ∘ r_*`, with `π₁(A, r a)` identified with `π₁(A, a)` along `r a = a`. Catches a notion
that topological retractions do not satisfy.
Catalogue: ht-def-retracting-homomorphism. -/
theorem _root_.Subgroup.RetractingHom.Sanity.exists_retractingHom_range_map_val {X : Type*}
    [TopologicalSpace X] {A : Set X} (r : C(X, A)) (hr : ∀ a : A, r a = a) (a : A) :
    ∃ iStar : (mk a ⟶ mk a) →* (mk (a : X) ⟶ mk (a : X)),
      (∀ p, iStar p = (map ⟨Subtype.val, continuous_subtype_val⟩).map p) ∧
      Nonempty (Subgroup.RetractingHom iStar.range) := by
  set i : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hri : r.comp i = ContinuousMap.id A := ContinuousMap.ext hr
  have e : mk (r a) = mk a := congrArg mk (hr a)
  let iStar := (map i).mapVertexGroup (mk a)
  let ρ₀ : (mk (a : X) ⟶ mk (a : X)) →* (mk (a : X) ⟶ mk (a : X)) :=
    iStar.comp ((Groupoid.vertexGroupIsomOfMap (eqToHom e)).toMonoidHom.comp
      ((map r).mapVertexGroup (mk (a : X))))
  refine ⟨iStar, fun _ => rfl, ⟨⟨ρ₀.codRestrict iStar.range fun g => ⟨_, rfl⟩, ?_⟩⟩⟩
  rintro ⟨_, p, rfl⟩
  apply Subtype.ext
  change iStar (Groupoid.vertexGroupIsomOfMap (eqToHom e) ((map r).map ((map i).map p))) =
    iStar p
  congr 1
  have h := Functor.hcongr_hom (congrArg map hri) p
  have hcomp : (map r).map ((map i).map p) = (map (r.comp i)).map p := by
    induction p using Quotient.inductionOn; rfl
  have hid : (map (ContinuousMap.id A)).map p = p := by
    induction p using Quotient.inductionOn; rfl
  rw [← hcomp, hid] at h
  have key := (conj_eqToHom_iff_heq' p _ e.symm e).2 h.symm
  exact (Groupoid.vertexGroupIsomOfMap_apply _ _).trans
    ((congrArg (· ≫ _) ((Groupoid.inv_eq_inv _).trans (inv_eqToHom e))).trans key.symm)

end FundamentalGroupoid

namespace FundamentalGroupoid.Sanity

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : ι → Set X) (x₀ : X)
  (hx : ∀ α, x₀ ∈ A α)

/-- Unfolding `wordProd` on a nonempty word (helper rewriting lemma). -/
theorem wordProd_cons (t : Σ α, mk (⟨x₀, hx α⟩ : A α) ⟶ mk (⟨x₀, hx α⟩ : A α))
    (w : List (Σ α, mk (⟨x₀, hx α⟩ : A α) ⟶ mk (⟨x₀, hx α⟩ : A α))) :
    wordProd A x₀ hx (t :: w) =
      ((map ⟨Subtype.val, continuous_subtype_val⟩).map t.2 : mk x₀ ⟶ mk x₀) ≫
        wordProd A x₀ hx w :=
  rfl

/-- Degenerate case: the empty word has value `𝟙`. Catches a fold seeded with another element.
Catalogue: ht-def-factorization-of-an-element-of-1-x. -/
theorem wordProd_nil : wordProd A x₀ hx [] = 𝟙 _ := rfl

/-- `wordProd` of a concatenation is the composite, left word first. Catches the letters
composed right to left (the opposite multiplication on `π₁`).
Catalogue: ht-def-factorization-of-an-element-of-1-x. -/
theorem wordProd_append (w₁ w₂ : List (Σ α, mk (⟨x₀, hx α⟩ : A α) ⟶ mk (⟨x₀, hx α⟩ : A α))) :
    wordProd A x₀ hx (w₁ ++ w₂) = wordProd A x₀ hx w₁ ≫ wordProd A x₀ hx w₂ := by
  induction w₁ with
  | nil => exact (Category.id_comp _).symm
  | cons t w ih =>
    rw [List.cons_append, wordProd_cons, wordProd_cons, ih]
    exact (Category.assoc _ _ _).symm

/-- A one-letter word has value the letter pushed into `X`. Catches letters not pushed along the
inclusion `A α ↪ X`, or dropped.
Catalogue: ht-def-factorization-of-an-element-of-1-x. -/
theorem wordProd_singleton (α : ι) (a : mk (⟨x₀, hx α⟩ : A α) ⟶ mk (⟨x₀, hx α⟩ : A α)) :
    wordProd A x₀ hx [⟨α, a⟩] = (map ⟨Subtype.val, continuous_subtype_val⟩).map a :=
  Category.comp_id _

/-- The identity has the empty factorization. Catches a definition demanding a nonempty
(or reduced nonempty) word.
Catalogue: ht-def-factorization-of-an-element-of-1-x. -/
def factorizationId : Factorization A x₀ hx (𝟙 _) := ⟨[], rfl⟩

/-- Characterisation: each move preserves `wordProd`. Catches a `combine` that composes in the
wrong order, or a `reinterpret` that changes the class (wrong inclusions).
Catalogue: ht-def-equivalent-factorizations. -/
theorem wordProd_eq_of_move {w w' : List (Σ α, mk (⟨x₀, hx α⟩ : A α) ⟶ mk (⟨x₀, hx α⟩ : A α))}
    (h : Factorization.Move A x₀ hx w w') : wordProd A x₀ hx w = wordProd A x₀ hx w' := by
  cases h with
  | combine l r α a b =>
    rw [wordProd_append, wordProd_append, wordProd_cons, wordProd_cons, wordProd_cons]
    congr 1
    erw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm
  | reinterpret l r α β c =>
    rw [wordProd_append, wordProd_append, wordProd_cons, wordProd_cons]
    congr 2
    induction c using Quotient.inductionOn
    rfl

/-- Non-instance: no move starts from the empty word. Catches moves that insert letters
(e.g. an inserted identity letter), which Hatcher's moves do not do.
Catalogue: ht-def-equivalent-factorizations. -/
theorem not_move_nil (w : List (Σ α, mk (⟨x₀, hx α⟩ : A α) ⟶ mk (⟨x₀, hx α⟩ : A α))) :
    ¬ Factorization.Move A x₀ hx [] w := by
  have key : ∀ {v v'}, Factorization.Move A x₀ hx v v' → v ≠ [] := by
    intro v v' h
    cases h <;> simp
  exact fun h => key h rfl

/-- Equivalence is reflexive. Catches the bare move relation (not its generated equivalence).
Catalogue: ht-def-equivalent-factorizations. -/
theorem equivalent_refl {g : mk x₀ ⟶ mk x₀} (u : Factorization A x₀ hx g) :
    u.Equivalent A x₀ hx u :=
  Relation.EqvGen.refl _

end FundamentalGroupoid.Sanity

namespace HawaiianEarring.Sanity

/-- The origin lies on the earring. Catches circles centred at the origin.
Catalogue: ht-con-hawaiian-earring. -/
theorem zero_mem : ((0, 0) : ℝ × ℝ) ∈ hawaiianEarring := by
  simp only [hawaiianEarring, Set.mem_iUnion]
  exact ⟨1, le_rfl, by simp [hawaiianEarringCircle]⟩

/-- `(2/n, 0)`, the far point of `Cₙ`, lies on the earring. Catches radius `1/n` with
centre `(1/(2n), 0)` or radius `1/(2n)`.
Catalogue: ht-con-hawaiian-earring. -/
theorem two_div_mem (n : ℕ) (hn : 1 ≤ n) :
    ((2 / (n : ℝ), 0) : ℝ × ℝ) ∈ hawaiianEarring := by
  simp only [hawaiianEarring, Set.mem_iUnion]
  exact ⟨n, hn, by simp only [hawaiianEarringCircle, Set.mem_ofPred_eq]; ring⟩

/-- Non-instance: the earring lies in the half-plane `x ≥ 0` (every circle is tangent to the
`y`-axis at the origin). Catches circles centred at `(-1/n, 0)` or at the origin.
Catalogue: ht-con-hawaiian-earring. -/
theorem nonneg_fst {p : ℝ × ℝ} (hp : p ∈ hawaiianEarring) : 0 ≤ p.1 := by
  simp only [hawaiianEarring, Set.mem_iUnion] at hp
  obtain ⟨n, hn, hp⟩ := hp
  simp only [hawaiianEarringCircle, Set.mem_ofPred_eq] at hp
  have : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  nlinarith [sq_nonneg p.2, sq_nonneg p.1]

end HawaiianEarring.Sanity

namespace FundamentalGroupoid.Sanity

/-- Agreement: in Mathlib's `FundamentalGroupoid X` the morphisms `x ⟶ y` are exactly the
homotopy classes of paths (`Path.Homotopic.Quotient x y`) from `x` to `y` (so `End(x)` is
`π₁(X, x)`), and composition is concatenation, first then second.
Catalogue: ht-def-fundamental-groupoid-3. -/
theorem fundamentalGroupoid_hom_agreement {X : Type*} [TopologicalSpace X] (x y : X) :
    (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) = Path.Homotopic.Quotient x y ∧
      ∀ {z : X} (p : Path x y) (q : Path y z),
        (fromPath (Path.Homotopic.Quotient.mk p) ≫ fromPath (Path.Homotopic.Quotient.mk q) :
          FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk z) =
          fromPath (Path.Homotopic.Quotient.mk (p.trans q)) :=
  ⟨rfl, fun _ _ => rfl⟩

end FundamentalGroupoid.Sanity

namespace ContractibleSpace.Sanity

/-- Agreement: Mathlib's `ContractibleSpace X` says `X` has the homotopy type of a point, and
this amounts to the identity of `X` being nullhomotopic (homotopic to a constant map).
Catalogue: ht-def-contractible-space. -/
theorem contractibleSpace_agreement (X : Type*) [TopologicalSpace X] :
    (ContractibleSpace X ↔ Nonempty (ContinuousMap.HomotopyEquiv X Unit)) ∧
      (ContractibleSpace X ↔ (ContinuousMap.id X).Nullhomotopic) :=
  ⟨⟨fun _ => ContractibleSpace.hequiv_unit X, fun h => ⟨h⟩⟩,
    contractible_iff_id_nullhomotopic X⟩

end ContractibleSpace.Sanity

namespace Subgroup.RetractingHom.Sanity

/-- The first factor `ℤ × 0` of `ℤ × ℤ` (written multiplicatively). -/
abbrev firstFactor_prep : Subgroup (Multiplicative ℤ × Multiplicative ℤ) :=
  (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range

/-- The retracting homomorphism `ℤ × ℤ → ℤ × 0`, `(m, n) ↦ (m, 0)`: the projection onto the first
factor, the map induced on `π₁` by the retraction of the torus `S¹ × S¹` onto `S¹ × {1}`. The
subgroup is proper and nontrivial and the kernel `0 × ℤ` is nontrivial.
Original citation: Hatcher, Algebraic Topology, p. 36.
See more: Wan, Quasi-retracts of groups, arXiv:2501.02238, §1.1.
Catalogue: ht-def-retracting-homomorphism. -/
def retractProdFst_prepWitness : Subgroup.RetractingHom firstFactor_prep where
  toMonoidHom := ((MonoidHom.inl _ _).comp (MonoidHom.fst _ _)).codRestrict firstFactor_prep
    fun g => ⟨g.1, rfl⟩
  map_subgroup' := by
    rintro ⟨_, m, rfl⟩
    rfl

variable {G : Type*} [Group G]

/-- Characterisation: `ρ` followed by the inclusion `H ↪ G` has image exactly `H`, i.e. `ρ` is a
homomorphism onto `H`. Catches a notion whose map lands in `G` (an endomorphism of `G` fixing `H`
pointwise) rather than in `H`.
Catalogue: ht-def-retracting-homomorphism. -/
theorem range_subtype_comp {H : Subgroup G} (ρ : Subgroup.RetractingHom H) :
    (H.subtype.comp ρ.toMonoidHom).range = H := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact (ρ.toMonoidHom x).2
  · intro hg
    exact ⟨g, congrArg Subtype.val (ρ.map_subgroup' ⟨g, hg⟩)⟩

end Subgroup.RetractingHom.Sanity

namespace FundamentalGroupoid.Sanity.TorusPrep

/-- The torus `S¹ × S¹`. -/
abbrev Torus : Type := Circle × Circle

/-- The standard generator of `π₁(S¹, 1)`: `t ↦ e^{2πit}`. -/
def circleLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t)
  continuous_toFun := by fun_prop
  source' := by simp [Circle.exp_zero]
  target' := by simp

/-- The two coordinate circles of the torus: `false ↦ S¹ × {1}`, `true ↦ {1} × S¹`. -/
def coordCircle : Bool → Set Torus
  | false => {p | p.2 = 1}
  | true => {p | p.1 = 1}

/-- The base point `(1, 1)` lies on both coordinate circles. -/
theorem one_mem_coordCircle : ∀ b, (1 : Torus) ∈ coordCircle b
  | false => rfl
  | true => rfl

/-- The horizontal generator `t ↦ (e^{2πit}, 1)`, a loop in `S¹ × {1}`. -/
def horizontalLoop :
    Path (⟨1, one_mem_coordCircle false⟩ : coordCircle false)
      ⟨1, one_mem_coordCircle false⟩ where
  toFun t := ⟨(circleLoop t, 1), rfl⟩
  continuous_toFun := by fun_prop
  source' := by ext <;> simp
  target' := by ext <;> simp

/-- The vertical generator `t ↦ (1, e^{2πit})`, a loop in `{1} × S¹`. -/
def verticalLoop :
    Path (⟨1, one_mem_coordCircle true⟩ : coordCircle true)
      ⟨1, one_mem_coordCircle true⟩ where
  toFun t := ⟨(1, circleLoop t), rfl⟩
  continuous_toFun := by fun_prop
  source' := by ext <;> simp
  target' := by ext <;> simp

/-- The class of the diagonal loop `t ↦ (e^{2πit}, e^{2πit})` in `π₁(S¹ × S¹, (1, 1))`. -/
def diagonalClass :
    FundamentalGroupoid.mk (1 : Torus) ⟶ FundamentalGroupoid.mk (1 : Torus) :=
  ⟦circleLoop.prod circleLoop⟧

end FundamentalGroupoid.Sanity.TorusPrep

namespace FundamentalGroupoid.Sanity

open TorusPrep in
/-- The diagonal loop of the torus `S¹ × S¹`, covered by its coordinate circles `S¹ × {1}` and
`{1} × S¹`, factors as `[horizontal][vertical]`: a two-letter word with one letter in each
piece, of a nontrivial element of `π₁(S¹ × S¹) ≅ ℤ²`.
Original citation: Hatcher, Algebraic Topology, §1.2.
See more: Martin, Math 821: Van Kampen's Theorem — The Proof, §7, proof of (2).
Catalogue: ht-def-factorization-of-an-element-of-1-x. -/
def torusFactorization_prepWitness :
    Factorization coordCircle 1 one_mem_coordCircle diagonalClass where
  word := [⟨false, ⟦horizontalLoop⟧⟩, ⟨true, ⟦verticalLoop⟧⟩]
  wordProd_eq := by
    have h : FundamentalGroupoid.wordProd coordCircle 1 one_mem_coordCircle
        [⟨false, ⟦horizontalLoop⟧⟩, ⟨true, ⟦verticalLoop⟧⟩] =
        Path.Homotopic.Quotient.trans
          (Path.Homotopic.prod (.mk circleLoop) (Path.Homotopic.Quotient.refl 1))
          (Path.Homotopic.Quotient.trans
            (Path.Homotopic.prod (Path.Homotopic.Quotient.refl 1) (.mk circleLoop))
            (Path.Homotopic.Quotient.refl _)) :=
      rfl
    rw [h, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.comp_prod_eq_prod_comp,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]
    rfl

/-- The identity of `π₁(point)` has the empty factorization `[]`. Catches a definition demanding
a nonempty word `[f₁]⋯[fₖ]`, `k ≥ 1`.
Catalogue: ht-def-factorization-of-an-element-of-1-x. -/
theorem exists_factorization_word_nil_unit :
    ∃ u : Factorization (fun _ : Unit => (Set.univ : Set Unit)) () (fun _ => Set.mem_univ _)
      (𝟙 _), u.word = [] :=
  ⟨⟨[], rfl⟩, rfl⟩

/-- No move turns the empty word into the one-letter word `[𝟙]` (cover of the point by itself).
Catches a move inserting an identity letter, which Hatcher's moves do not include.
Catalogue: ht-def-equivalent-factorizations. -/
theorem not_move_nil_unit :
    ¬ Factorization.Move (fun _ : Unit => (Set.univ : Set Unit)) () (fun _ => Set.mem_univ _)
      [] [⟨(), 𝟙 _⟩] :=
  not_move_nil _ _ _ _

end FundamentalGroupoid.Sanity

namespace HawaiianEarring.Sanity

/-- The far point `(1, 0)` of `C₂` lies on `C₂`: the circle of radius `1/2` centred at
`(1/2, 0)`. Catches the circle equation with the radius not squared (`… = 1/n`), which agrees
with the correct one only for `n = 1`.
Catalogue: ht-con-hawaiian-earring. -/
theorem one_zero_mem_circle_two : ((1, 0) : ℝ × ℝ) ∈ hawaiianEarringCircle 2 := by
  norm_num [hawaiianEarringCircle]

end HawaiianEarring.Sanity

attribute [local simp] hawaiianEarringCircle

namespace AliasAgreement.SpaceA
universe u
open Set CategoryTheory Topology
open scoped ContDiff Manifold

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-fundamental-groupoid-3. -/
theorem fundamentalGroupoid_hom_iff (X : Type*) [TopologicalSpace X] :
    (∀ {x y : X} (g : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y),
        ∃ p : Path x y, g = FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)) ∧
    (∀ {x y : X} (p q : Path x y),
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) =
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) ↔ p.Homotopic q) ∧
    (∀ {x y z : X} (p : Path x y) (q : Path y z),
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) ≫
            FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) =
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.trans q))) ∧
    ∀ x : X, 𝟙 (FundamentalGroupoid.mk x) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) := by
  first
  | exact Aliases.SpaceA.fundamentalGroupoid_hom_iff
      (X := X)
  | exact Aliases.SpaceA.fundamentalGroupoid_hom_iff
      (X := X) ..
  | (apply Aliases.SpaceA.fundamentalGroupoid_hom_iff <;> assumption)

end AliasAgreement.SpaceA
