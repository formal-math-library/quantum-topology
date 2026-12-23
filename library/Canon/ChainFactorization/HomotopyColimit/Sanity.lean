import Canon.ChainFactorization.HomotopyColimit
import Canon.Lemmas.FurtherNotions.HomotopyColimit.GreatestIndex
import Canon.Lemmas.FurtherNotions.HomotopyColimit.Pushout
import Canon.Lemmas.StatementNotions.HomotopyColimit.Vertex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.Single

/-!
# Tests for the homotopy colimit

* In degree `n` it is the sum of one copy of the degree `q` part of `F x₀` for each sequence
  `x₀ ≤ ⋯ ≤ xₘ` with `q + m = n`, the sequences that repeat a term included.
* On every sequence the differential is the one that the source displays; written out for one, two
  and three terms.
* Every cocone extends along the inclusions of the one-term sequences.
* With a greatest index, the inclusion of the complex there is a quasi-isomorphism.
* The homotopy colimit of exact complexes is exact.
* The homotopy colimit of `point ← two points → point` has the first homology of a circle, though
  the colimit is a point; for `V ⧸ N₁ ← V → V ⧸ N₂` it is `N₁ ⊓ N₂`.
* For the constant diagram of a line on two indices the inclusions are not zero.
-/

noncomputable section

namespace ChainFactorization.HomotopyColimitSanity

universe v u

open CategoryTheory Limits

variable {P : Type} [Preorder P] {C : Type u} [Category.{v} C] [Preadditive C]
  [∀ J : Type, HasColimitsOfShape (Discrete J) C] (F : P ⥤ ChainComplex C ℕ)

/-- In degree `n` the homotopy colimit is the **sum** of the copies: a map out of it may be
prescribed, in one way, on the degree `q` part of the copy at each sequence of `m + 1` terms with
`q + m = n`. -/
theorem sum {n : ℕ} {Z : C}
    (f : ∀ (q m : ℕ) (_ : q + m = n) (σ : Fin (m + 1) →o P), (F.obj (σ 0)).X q ⟶ Z) :
    ∃! p : (hocolim F).X n ⟶ Z, ∀ q m h σ, hocolim.ι F σ q h ≫ p = f q m h σ :=
  hocolim.existsUnique_desc F f

/-- The sequence `σ` without its term number `i`. -/
abbrev without {m : ℕ} (σ : Fin (m + 2) →o P) (i : Fin (m + 2)) : Fin (m + 1) →o P :=
  σ.comp i.succAboveOrderEmb.toOrderHom

/-- The **differential** of the source at any sequence with more than one term. The map applied to
the term number `i` of the sum is `F x₀ ⟶ F x₁` for `i = 0` and the identity for `i > 0`. -/
theorem d_sequence {m : ℕ} (σ : Fin (m + 2) →o P) (q : ℕ) {n : ℕ} (h : q + 1 + m = n) :
    hocolim.ι F σ (q + 1) (n := n + 1) (by omega) ≫ (hocolim F).d (n + 1) n =
      (F.obj (σ 0)).d (q + 1) q ≫ hocolim.ι F σ q (by omega) + (-1 : ℤ) ^ (q + 1) •
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          (F.map (homOfLE (σ.monotone (Fin.zero_le (i.succAbove 0))))).f (q + 1) ≫
            hocolim.ι F (without σ i) (q + 1) h :=
  hocolim.ι_d F σ q h

/-- The differential from internal degree `0` at any sequence with more than one term. -/
theorem d_sequence_zero {m : ℕ} (σ : Fin (m + 2) →o P) :
    hocolim.ι F σ 0 (n := m + 1) (by omega) ≫ (hocolim F).d (m + 1) m =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (F.map (homOfLE (σ.monotone (Fin.zero_le (i.succAbove 0))))).f 0 ≫
          hocolim.ι F (without σ i) 0 (by omega) :=
  hocolim.ι_d_zero F σ

/-- The sequence `x ≤ y`. -/
abbrev pair {x y : P} (h : x ≤ y) : Fin 2 →o P :=
  ⟨![x, y], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The sequence `x`. -/
abbrev point (x : P) : Fin 1 →o P := OrderHom.const _ x

/-- The inclusion at a sequence with one term. -/
abbrev ι₀ (x : P) (q : ℕ) : (F.obj x).X q ⟶ (hocolim F).X q := hocolim.ι F (point x) q rfl

/-- On a sequence with one term the differential is that of the complex. -/
theorem d_point (x : P) (q : ℕ) :
    hocolim.ι F (point x) (q + 1) (n := q + 1) rfl ≫ (hocolim F).d (q + 1) q =
      (F.obj x).d (q + 1) q ≫ hocolim.ι F (point x) q rfl :=
  hocolim.ι_point_d F x q

/-- The source's differential on a sequence `x ≤ y`, in internal degree `q + 1`. -/
theorem d_pair {x y : P} (hxy : x ≤ y) (q : ℕ) :
    hocolim.ι F (pair hxy) (q + 1) (n := q + 2) rfl ≫ (hocolim F).d (q + 2) (q + 1) =
      (F.obj x).d (q + 1) q ≫ hocolim.ι F (pair hxy) q rfl +
        (-1 : ℤ) ^ (q + 1) •
          ((F.map (homOfLE hxy)).f (q + 1) ≫ ι₀ F y (q + 1) - ι₀ F x (q + 1)) :=
  hocolim.ι_pair_d F hxy q

/-- The differential from internal degree `0` on a sequence `x ≤ y`. -/
theorem d_pair_zero {x y : P} (hxy : x ≤ y) :
    hocolim.ι F (pair hxy) 0 (n := 1) rfl ≫ (hocolim F).d 1 0 =
      (F.map (homOfLE hxy)).f 0 ≫ ι₀ F y 0 - ι₀ F x 0 :=
  hocolim.ι_pair_d_zero F hxy

/-- In degree `0` a map on one complex of the diagram extends by zero on the other ones. -/
theorem exists_separate {Z : ChainComplex C ℕ} (x : P) (c : F.obj x ⟶ Z) :
    ∃ p : (hocolim F).X 0 ⟶ Z.X 0, ι₀ F x 0 ≫ p = c.f 0 ∧ ∀ y, y ≠ x → ι₀ F y 0 ≫ p = 0 := by
  classical
  obtain ⟨p, hp, -⟩ := sum F (n := 0) (Z := Z.X 0) fun q m h σ =>
    if e : σ 0 = x then (eqToHom (congrArg F.obj e) ≫ c).f q ≫
      eqToHom (congrArg Z.X (Nat.add_eq_zero_iff.1 h).1) else 0
  refine ⟨p, (hp 0 0 rfl (point x)).trans ((dif_pos rfl).trans ?_),
    fun y hy => (hp 0 0 rfl (point y)).trans (dif_neg hy)⟩
  exact (Category.comp_id _).trans (congrArg (·.f 0) (Category.id_comp c))

/-- The sequence `x ≤ y ≤ z`. -/
abbrev triple {x y z : P} (h : x ≤ y) (h' : y ≤ z) : Fin 3 →o P :=
  ⟨![x, y, z], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [h.trans h']⟩

/-- The inclusion at a sequence `x ≤ y` in internal degree `0`. -/
abbrev ι₁ {x y : P} (h : x ≤ y) : (F.obj x).X 0 ⟶ (hocolim F).X 1 :=
  hocolim.ι F (pair h) 0 rfl

/-- The differential from internal degree `0` on a sequence `x ≤ y ≤ z`: the signs alternate and
only the face omitting `x` applies the map. -/
theorem d_triple_zero {x y z : P} (h : x ≤ y) (h' : y ≤ z) :
    hocolim.ι F (triple h h') 0 (n := 2) rfl ≫ (hocolim F).d 2 1 =
      (F.map (homOfLE h)).f 0 ≫ ι₁ F h' - ι₁ F (h.trans h') + ι₁ F h :=
  hocolim.ι_triple_d_zero F h h'

/-- A cocone gives an augmentation restricting to its legs. -/
theorem exists_desc (c : Cocone F) :
    ∃ D : hocolim F ⟶ c.pt, ∀ x q, ι₀ F x q ≫ D.f q = (c.ι.app x).f q :=
  ⟨FieldTheoryResults.BlobGluing.hocolimDesc c, fun x q =>
    congr(HomologicalComplex.Hom.f $(hocolim.vertex_desc c x) q)⟩

/-- A line in degree `0`. -/
abbrev line : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (ChainComplex.single₀ _).obj (ModuleCat.of ℚ ℚ)

/-- The constant diagram of a line on `false ≤ true`. -/
abbrev lines : Bool ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ := (Functor.const Bool).obj line

/-- The inclusions are not zero. -/
theorem ι₀_ne_zero (b : Bool) : ι₀ lines b 0 ≠ 0 := fun h => by
  obtain ⟨D, hD⟩ := exists_desc lines ⟨line, { app := fun _ => 𝟙 line }⟩
  have := (hD b 0).symm
  rw [h, Limits.zero_comp] at this
  have h1 := congrArg (fun f : line.X 0 ⟶ line.X 0 => f ((1 : ℚ) :)) this
  simp at h1
  exact one_ne_zero (α := ℚ) h1

section Homology

open FurtherNotions.HomotopyColimit

universe w

variable {K : Type w} [CommRing K]

/-- With a greatest index `t`, the inclusion of the complex at `t` is a quasi-isomorphism. -/
theorem quasiIso_top (F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ) (t : P) (ht : ∀ x, x ≤ t) :
    ∃ i : F.obj t ⟶ hocolim F, (∀ q, i.f q = ι₀ F t q) ∧ QuasiIso i := by
  refine ⟨hocolim.vertex F t, fun q => rfl, ?_⟩
  have h := quasiIso_hocolimDesc_greatest F ht
  have e : hocolim.vertex F t ≫ FieldTheoryResults.BlobGluing.hocolimDesc (greatestCocone F ht) = 𝟙 _ :=
    (hocolim.vertex_desc _ t).trans (F.map_id t)
  exact quasiIso_of_comp_right _ (FieldTheoryResults.BlobGluing.hocolimDesc (greatestCocone F ht))
    (hφφ' := e.symm ▸ (inferInstance : QuasiIso (𝟙 (F.obj t))))

/-- The homotopy colimit of exact complexes is exact. -/
theorem exact_of_exact (F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ)
    (h : ∀ x q, (F.obj x).ExactAt q) (n : ℕ) : (hocolim F).ExactAt n :=
  exactAt_hocolim h n

/-- The homotopy colimit of `V ⧸ N₁ ← V → V ⧸ N₂` has first homology `N₁ ⊓ N₂`. -/
theorem pushout_homology {V : Type w} [AddCommGroup V] [Module K V] (N₁ N₂ : Submodule K V) :
    Nonempty ((hocolim (pushout N₁ N₂)).homology 1 ≃ₗ[K] ↥(N₁ ⊓ N₂)) :=
  nonempty_homology_one N₁ N₂

/-- The pairs with sum zero: the classes of two points that vanish at one point. -/
abbrev sumZero : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)

/-- The homotopy colimit of `point ← two points → point` has the first homology of a **circle**. -/
theorem circle : Nonempty ((hocolim (pushout sumZero sumZero)).homology 1 ≃ₗ[ℚ] ℚ) := by
  obtain ⟨e⟩ := nonempty_homology_one sumZero sumZero
  refine ⟨e ≪≫ₗ LinearEquiv.ofEq _ _ (inf_idem sumZero) ≪≫ₗ ?_⟩
  exact LinearEquiv.ofBijective (LinearMap.fst ℚ ℚ ℚ ∘ₗ sumZero.subtype)
    ⟨fun x y h => Subtype.ext (Prod.ext h (add_left_cancel
      ((LinearMap.mem_ker.1 x.2).trans ((congrArg (· + y.1.2) h).trans y.2).symm))),
      fun a => ⟨⟨(a, -a), add_neg_cancel a⟩, rfl⟩⟩

end Homology

end ChainFactorization.HomotopyColimitSanity

end
