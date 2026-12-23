import Canon.AlgebraicTopology.SteenrodAlgebra.Basic
import Canon.AlgebraicTopology.Spectrum.Completion
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Basic
import Canon.AlgebraicTopology.Spectrum.SModule.TorExt
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Triangulated.Yoneda

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory Pretriangulated Pretriangulated.Opposite

noncomputable section

namespace CategoryTheory

/-- An *exact couple* (Adams grading): abelian groups `D^{s,n}`, `E^{s,n}` (`s` the filtration) with
`i : D^{s+1,n} → D^{s,n}`, `j : D^{s,n} → E^{s,n}`, `k : E^{s,n} → D^{s+1,n+1}`, exact at each term.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.5.
See more: Stacks Project, Tag 011P; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2. -/
structure ExactCouple where
  /-- `D^{s,n}`. -/ D : ℤ → ℤ → AddCommGrpCat.{w}
  /-- `E^{s,n}`. -/ E : ℤ → ℤ → AddCommGrpCat.{w}
  /-- `i : D^{s+1,n} → D^{s,n}`. -/ i : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → ∀ n, D s₁ n ⟶ D s₀ n
  /-- `j : D^{s,n} → E^{s,n}`. -/ j : ∀ s n, D s n ⟶ E s n
  /-- `k : E^{s,n} → D^{s+1,n+1}`. -/
  k : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → ∀ n₀ n₁ : ℤ, n₀ + 1 = n₁ → (E s₀ n₀ ⟶ D s₁ n₁)
  i_j : ∀ s₀ s₁ h n, i s₀ s₁ h n ≫ j s₀ n = 0
  j_k : ∀ s₀ s₁ h n₀ n₁ h', j s₀ n₀ ≫ k s₀ s₁ h n₀ n₁ h' = 0
  k_i : ∀ s₀ s₁ h n₀ n₁ h', k s₀ s₁ h n₀ n₁ h' ≫ i s₀ s₁ h n₁ = 0
  exact_i_j : ∀ s₀ s₁ h n, (ShortComplex.mk _ _ (i_j s₀ s₁ h n)).Exact
  exact_j_k : ∀ s₀ s₁ h n₀ n₁ h', (ShortComplex.mk _ _ (j_k s₀ s₁ h n₀ n₁ h')).Exact
  exact_k_i : ∀ s₀ s₁ h n₀ n₁ h', (ShortComplex.mk _ _ (k_i s₀ s₁ h n₀ n₁ h')).Exact

namespace ExactCouple

variable (X : ExactCouple.{w})

/-- The image of `iᵐ : D^{s+m,n} → D^{s,n}`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.5.
See more: Stacks Project, Tag 011P; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2. -/
def imageIter : ℕ → ∀ s n : ℤ, AddSubgroup (X.D s n)
  | 0, _, _ => ⊤
  | m + 1, s, n => (imageIter m (s + 1) n).map (X.i s (s + 1) rfl n).hom

/-- The kernel of `iᵐ : D^{s,n} → D^{s-m,n}`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.5.
See more: Stacks Project, Tag 011P; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2. -/
def kernelIter : ℕ → ∀ s n : ℤ, AddSubgroup (X.D s n)
  | 0, _, _ => ⊥
  | m + 1, s, n => (kernelIter m (s - 1) n).comap (X.i (s - 1) s (by omega) n).hom

/-- The page `E_r^{s,n} = Z_r/B_r` (`r ≥ 1`) of the spectral sequence of the couple:
`Z_r = k⁻¹(im iʳ⁻¹ : D^{s+r,n+1} → D^{s+1,n+1})`, `B_r = j(ker iʳ⁻¹ : D^{s,n} → D^{s-r+1,n})`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.5.
See more: Stacks Project, Tag 011P; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2. -/
def page (r : ℕ+) (s n : ℤ) : AddCommGrpCat.{w} :=
  let Z := (X.imageIter r.natPred (s + 1) (n + 1)).comap (X.k s (s + 1) rfl n (n + 1) rfl).hom
  let B := (X.kernelIter r.natPred s n).map (X.j s n).hom
  AddCommGrpCat.of (Z ⧸ B.addSubgroupOf Z)

/-- The composite `iᵐ : D^{t,n} → D^{s,n}` (`s + m = t`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.5.
See more: Stacks Project, Tag 011P; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2. -/
def iIter : ∀ (m : ℕ) (s t n : ℤ), s + m = t → (X.D t n ⟶ X.D s n)
  | 0, _, _, n, _ => eqToHom (congrArg (X.D · n) (by omega))
  | m + 1, s, t, n, _ => iIter m (s + 1) t n (by omega) ≫ X.i s (s + 1) rfl n

/-- The *differential* `d_r : E_r^{s,n} → E_r^{s+r,n+1}` of the spectral sequence of the couple:
`d_r[x] = [j y]` where `k x = iʳ⁻¹ y` (`x ∈ Z_r`). Well defined: `y` is unique up to `ker iʳ⁻¹`,
whose image under `j` is `B_r^{s+r,n+1}`, and `k` vanishes on `B_r^{s,n} = j(ker iʳ⁻¹)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.5.
See more: Stacks Project, Tag 011P; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2. -/
def d (r : ℕ+) (s n : ℤ) : X.page r s n ⟶ X.page r (s + r) (n + 1) :=
  have hr : s + 1 + r.natPred = s + r := by have := PNat.natPred_add_one r; omega
  have iIter_succ' : ∀ (m : ℕ) (a b c : ℤ) (h : a + (m + 1 : ℕ) = b), X.iIter (m + 1) a b c h =
      X.i (b - 1) b (by omega) c ≫ X.iIter m a (b - 1) c (by omega) := by
    intro m
    induction m with
    | zero =>
      intro a b c _
      have key : ∀ (s₀ s₁ s₀' s₁' : ℤ) (h₀ : s₀ + 1 = s₁) (h₀' : s₀' + 1 = s₁') (e₀ : s₀ = s₀')
          (e₁ : s₁' = s₁), eqToHom (congrArg (X.D · c) e₁) ≫ X.i s₀ s₁ h₀ c =
            X.i s₀' s₁' h₀' c ≫ eqToHom (congrArg (X.D · c) e₀.symm) := by
        rintro s₀ s₁ _ _ h₀ h₀' rfl rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact key _ _ _ _ _ _ (by omega) (by omega)
    | succ m ih =>
      intro a b c _
      rw [iIter, ih (a + 1) b c (by omega), Category.assoc]
      rfl
  have imageIter_le_range : ∀ (m : ℕ) (a b c : ℤ) (h : a + m = b),
      X.imageIter m a c ≤ (X.iIter m a b c h).hom.range := by
    intro m
    induction m with
    | zero =>
      intro a b c _ y _
      refine ⟨(eqToHom (congrArg (X.D · c) (by omega : a = b))).hom y, ?_⟩
      change ((eqToHom _ : X.D a c ⟶ X.D b c) ≫ (eqToHom _ : X.D b c ⟶ X.D a c)).hom y = y
      simp only [eqToHom_trans, eqToHom_refl, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
    | succ m ih =>
      intro a b c _
      change (X.imageIter m (a + 1) c).map (X.i a (a + 1) rfl c).hom ≤
        (X.iIter m (a + 1) b c (by omega) ≫ X.i a (a + 1) rfl c).hom.range
      rw [AddCommGrpCat.hom_comp, ← AddMonoidHom.map_range]
      exact AddSubgroup.map_mono (ih (a + 1) b c (by omega))
  have ker_le_kernelIter : ∀ (m : ℕ) (a b c : ℤ) (h : a + m = b),
      (X.iIter m a b c h).hom.ker ≤ X.kernelIter m b c := by
    intro m
    induction m with
    | zero =>
      intro a b c h y hy
      have hy0 :
          (X.iIter 0 a b c h ≫ eqToHom (congrArg (X.D · c) (by omega : a = b))).hom y = 0 := by
        rw [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, hy, map_zero]
      simp only [iIter, eqToHom_trans, eqToHom_refl, AddCommGrpCat.hom_id,
        AddMonoidHom.id_apply] at hy0
      rw [hy0]
      exact zero_mem _
    | succ m ih =>
      intro a b c _ y hy
      rw [iIter_succ'] at hy
      exact ih a (b - 1) c (by omega) hy
  let φ := (X.iIter r.natPred (s + 1) (s + r) (n + 1) hr).hom
  let Z := (X.imageIter r.natPred (s + 1) (n + 1)).comap (X.k s (s + 1) rfl n (n + 1) rfl).hom
  let B := (X.kernelIter r.natPred s n).map (X.j s n).hom
  let Z' := (X.imageIter r.natPred (s + r + 1) (n + 1 + 1)).comap
    (X.k (s + r) (s + r + 1) rfl (n + 1) (n + 1 + 1) rfl).hom
  let B' := (X.kernelIter r.natPred (s + r) (n + 1)).map (X.j (s + r) (n + 1)).hom
  let g : X.D (s + r) (n + 1) →+ Z' ⧸ B'.addSubgroupOf Z' :=
    (QuotientAddGroup.mk' _).comp ((X.j (s + r) (n + 1)).hom.codRestrict Z' fun y => by
      change (X.j (s + r) (n + 1) ≫ X.k (s + r) (s + r + 1) rfl (n + 1) (n + 1 + 1) rfl).hom y ∈
        X.imageIter r.natPred (s + r + 1) (n + 1 + 1)
      rw [X.j_k]
      exact zero_mem _)
  let g' := QuotientAddGroup.lift φ.ker g fun y hy =>
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
      ⟨y, ker_le_kernelIter _ _ _ _ hr hy, rfl⟩)
  let kx : Z →+ φ.range := ((X.k s (s + 1) rfl n (n + 1) rfl).hom.comp Z.subtype).codRestrict _
    fun x => imageIter_le_range _ _ _ _ hr x.2
  let F := g'.comp ((QuotientAddGroup.quotientKerEquivRange φ).symm.toAddMonoidHom.comp kx)
  AddCommGrpCat.ofHom <| QuotientAddGroup.lift (B.addSubgroupOf Z) F fun x hx => by
    obtain ⟨z, -, hz⟩ := AddSubgroup.mem_addSubgroupOf.1 hx
    have hkx : kx x = 0 := Subtype.ext <| by
      change (X.k s (s + 1) rfl n (n + 1) rfl).hom (x : X.E s n) = 0
      rw [← hz]
      change (X.j _ _ ≫ X.k _ _ rfl _ _ rfl).hom z = 0
      rw [X.j_k]
      rfl
    change g' ((QuotientAddGroup.quotientKerEquivRange φ).symm (kx x)) = 0
    rw [hkx, map_zero, map_zero]

/-- The page `E_∞^{s,n} = Z_∞/B_∞`, `Z_∞ = ⋂_r Z_r` (the permanent cycles) and `B_∞ = ⋃_r B_r`
(the boundaries).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.5.
See more: Stacks Project, Tag 011P; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2. -/
def pageInfty (s n : ℤ) : AddCommGrpCat.{w} :=
  let Z := ⨅ m, (X.imageIter m (s + 1) (n + 1)).comap (X.k s (s + 1) rfl n (n + 1) rfl).hom
  let B := ⨆ m, (X.kernelIter m s n).map (X.j s n).hom
  AddCommGrpCat.of (Z ⧸ B.addSubgroupOf Z)

end ExactCouple

namespace Pretriangulated

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A *tower of distinguished triangles* `Y_{s+1} →a Y_s →b K_s →c Y_{s+1}[1]`, `s ∈ ℤ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.5.
See more: Stacks Project, Tag 011P; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2. -/
structure TriangleTower where
  /-- `Y_s`. -/ Y : ℤ → C
  /-- The cofibre `K_s`. -/ K : ℤ → C
  /-- `a : Y_{s+1} → Y_s`. -/ a : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → (Y s₁ ⟶ Y s₀)
  /-- `b : Y_s → K_s`. -/ b : ∀ s, Y s ⟶ K s
  /-- `c : K_s → Y_{s+1}[1]`. -/ c : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → (K s₀ ⟶ (Y s₁)⟦(1 : ℤ)⟧)
  distinguished : ∀ s₀ s₁ h, Triangle.mk (a s₀ s₁ h) (b s₀) (c s₀ s₁ h) ∈ distTriang C

variable {C}

namespace TriangleTower

variable (T : TriangleTower C)

/-- The exact couple of a tower under a homological functor `F`: `D^{s,n} = Fⁿ(Y_s)`,
`E^{s,n} = Fⁿ(K_s)` (`Fⁿ = F ∘ [n]`), `i = Fⁿ(a)`, `j = Fⁿ(b)`, `k` the connecting map.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.5.
See more: Stacks Project, Tag 011P; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2. -/
def exactCouple (F : C ⥤ AddCommGrpCat.{w}) [F.IsHomological] [F.ShiftSequence ℤ] :
    ExactCouple.{w} where
  D s n := (F.shift n).obj (T.Y s)
  E s n := (F.shift n).obj (T.K s)
  i s₀ s₁ h n := (F.shift n).map (T.a s₀ s₁ h)
  j s n := (F.shift n).map (T.b s)
  k s₀ s₁ h n₀ n₁ h' := F.homologySequenceδ (Triangle.mk _ _ (T.c s₀ s₁ h)) n₀ n₁ h'
  i_j s₀ s₁ h n := F.homologySequence_comp _ (T.distinguished s₀ s₁ h) n
  j_k s₀ s₁ h n₀ n₁ h' := F.comp_homologySequenceδ _ (T.distinguished s₀ s₁ h) n₀ n₁ h'
  k_i s₀ s₁ h n₀ n₁ h' := F.homologySequenceδ_comp _ (T.distinguished s₀ s₁ h) n₀ n₁ h'
  exact_i_j s₀ s₁ h n := F.homologySequence_exact₂ _ (T.distinguished s₀ s₁ h) n
  exact_j_k s₀ s₁ h n₀ n₁ h' := F.homologySequence_exact₃ _ (T.distinguished s₀ s₁ h) n₀ n₁ h'
  exact_k_i s₀ s₁ h n₀ n₁ h' := F.homologySequence_exact₁ _ (T.distinguished s₀ s₁ h) n₀ n₁ h'

/-- The *Ext exact couple* of a tower `Y_s = M_{-s}` and an object `N`: `D^{t,n} = [M_t, N[n]]`,
`E^{t,n} = [K_{-t-1}, N[n+1]]`, from the long exact sequences of `[-, N[*]]` (EKMM (5.5)).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.5.
See more: Rognes, Spectral Sequences, Definition 11.2.5; Christensen, Ideals in triangulated
categories, arXiv:math/9807071, §4, (4.1)–(4.2).
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free. -/
def extExactCouple (N : C) : ExactCouple.{v} :=
  let F := preadditiveYoneda.obj N
  let T' : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → Triangle Cᵒᵖ := fun s₀ s₁ h =>
    (triangleOpEquivalence C).functor.obj (op (Triangle.mk (T.a s₀ s₁ h) (T.b s₀) (T.c s₀ s₁ h)))
  have hT' s₀ s₁ h : T' s₀ s₁ h ∈ distTriang Cᵒᵖ := op_distinguished _ (T.distinguished s₀ s₁ h)
  { D t n := (F.shift n).obj (op (T.Y (-t)))
    E t n := (F.shift (n + 1)).obj (op (T.K (-(t + 1))))
    i t₀ t₁ h n := (F.shift n).map (T.a (-t₁) (-t₀) (by omega)).op
    j t n := F.homologySequenceδ (T' (-(t + 1)) (-t) (by omega)) n (n + 1) rfl
    k t₀ t₁ h n₀ n₁ h' := by subst h h'; exact (F.shift (n₀ + 1)).map (T.b (-(t₀ + 1))).op
    i_j t₀ t₁ h n := by subst h; exact F.comp_homologySequenceδ _ (hT' _ _ _) n (n + 1) rfl
    j_k t₀ t₁ h n₀ n₁ h' := by subst h h'; exact F.homologySequenceδ_comp _ (hT' _ _ _) _ _ rfl
    k_i t₀ t₁ h n₀ n₁ h' := by subst h h'; exact F.homologySequence_comp _ (hT' _ _ _) _
    exact_i_j t₀ t₁ h n := by subst h; exact F.homologySequence_exact₃ _ (hT' _ _ _) n (n + 1) rfl
    exact_j_k t₀ t₁ h n₀ n₁ h' := by
      subst h h'; exact F.homologySequence_exact₁ _ (hT' _ _ _) _ _ rfl
    exact_k_i t₀ t₁ h n₀ n₁ h' := by subst h h'; exact F.homologySequence_exact₂ _ (hT' _ _ _) _ }

end TriangleTower

/-- A *free resolution tower* of `M` over `R` (`C` stands for `𝒟_R`, `R` for the free module of rank
one): `Y_s = M_{-s}`, `M_p = M` for `p ≤ 0`, the cofibre `Σ²K_p` of `M_p → M_{p+1}` (`p ≥ 0`) a
coproduct of shifts of `R`, and `M_p → M_{p+1}` zero on `π_* = [R[*], -]`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IV.5.
See more: Stacks Project, Tag 011P; Miller, Lectures on Algebraic Topology, Definition 63.1; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: ht-con-exact-couple-construction-of-a-spectral-sequence-from-a-free-2. -/
structure FreeResolutionTower (R M : C) extends TriangleTower C where
  /-- `Y_0 = M_0 ≅ M`. -/ base : Y 0 ≅ M
  isIso_of_nonneg : ∀ s₀ s₁ (h : s₀ + 1 = s₁), 0 ≤ s₀ → IsIso (a s₀ s₁ h)
  /-- The cells of `K_s`. -/ basis : ℤ → Type w
  /-- The degree of a cell. -/ degree : ∀ s, basis s → ℤ
  /-- The inclusion of a cell `R[d] → K_s`. -/ cell : ∀ s (e : basis s), R⟦degree s e⟧ ⟶ K s
  /-- For `s < 0`, `K_s` is the coproduct of the cells `R[d] → K_s` (a free module). -/
  isCoproduct : ∀ s, s < 0 → IsColimit (Cofan.mk (K s) (cell s))
  homotopy_zero : ∀ s₀ s₁ (h : s₀ + 1 = s₁) (n : ℤ) (f : R⟦n⟧ ⟶ Y s₁), s₀ < 0 → f ≫ a s₀ s₁ h = 0

variable [MonoidalCategory C]

/-- A *mod `p` Adams resolution* of `X`: a tower with `Y_0 ≅ X`, `Y_s = X` for `s ≤ 0`, over an
object `H` with `π_*H = 𝔽_p` in degree `0` generated by `η : 𝕊 → H` (so `H = HF_p`), each `K_s`
(`s ≥ 0`) a retract of `H ∧ K_s` and each `b : Y_s → K_s` (`s ≥ 0`) injective on `π_*(H ∧ -)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.3, unnumbered display, p. 5.
Catalogue: ht-con-adams-spectral-sequence. -/
structure AdamsResolution (p : ℕ) [Fact p.Prime] (H X : C) extends TriangleTower C where
  /-- The unit `η : 𝕊 → H`. -/ unitH : 𝟙_ C ⟶ H
  homotopy_H : ∀ k : ℤ, k ≠ 0 → ∀ f : 𝟙_ C ⟶ H⟦k⟧, f = 0
  pi_zero_H : ∀ f : 𝟙_ C ⟶ H, ∃ m : ℕ, f = m • unitH
  p_smul_unitH : p • unitH = 0
  unitH_ne_zero : unitH ≠ 0
  /-- `Y_0 ≅ X`. -/ base : Y 0 ≅ X
  isIso_of_neg : ∀ s₀ s₁ (h : s₀ + 1 = s₁), s₀ < 0 → IsIso (a s₀ s₁ h)
  injective : ∀ s, 0 ≤ s → ∃ q : H ⊗ K s ⟶ K s, (λ_ (K s)).inv ≫ unitH ▷ K s ≫ q = 𝟙 _
  monic : ∀ s, 0 ≤ s → ∀ (n : ℤ) (f : 𝟙_ C ⟶ (H ⊗ Y s)⟦n⟧), f ≫ (H ◁ b s)⟦n⟧' = 0 → f = 0

/-- The *mod `p` Adams spectral sequence* of `X`: `E_r^{s,t}`, the page of the exact couple of an
Adams resolution under `π_0 = [𝕊, -]`, with `E_1^{s,t} = π_{t-s}(K_s) = [𝕊, K_s[s-t]]`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.3, unnumbered display, p. 5.
Catalogue: ht-con-adams-spectral-sequence. -/
def AdamsResolution.page {p : ℕ} [Fact p.Prime] {H X : C} (A : AdamsResolution p H X) (r : ℕ+)
    (s t : ℤ) : AddCommGrpCat.{v} :=
  (A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).page r s (s - t)

variable (C) in
/-- The *`n`-th stable stem* `πₙ(S) = [𝕊[n], 𝕊]`; the Adams spectral sequence of the sphere is
`AdamsResolution.page` for `X = 𝕊`, `E_2 = Ext_A(𝔽_p, 𝔽_p) ⇒ π_{t-s}(S)^_p`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 6, prose and displayed formula.
Catalogue: ht-con-adams-spectral-sequence-for-the-sphere. -/
def stableStem (n : ℤ) : AddCommGrpCat.{v} := AddCommGrpCat.of ((𝟙_ C)⟦n⟧ ⟶ 𝟙_ C)

end Pretriangulated

end CategoryTheory

namespace CoordinateFree

variable (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [IsUniverse U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

set_option hygiene false in
local notation "𝒲" => (fun _ _ f => Spectrum.IsWeakEquivalence f :
  MorphismProperty (Spectrum.{u, v} 𝕌))

variable {SH : Type*} [Category SH] (L : Spectrum.{u, v} 𝕌 ⥤ SH)

variable {U}

end CoordinateFree
