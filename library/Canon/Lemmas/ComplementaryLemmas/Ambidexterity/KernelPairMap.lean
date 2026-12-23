import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.KernelPairCylinder
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.PullbackCube

/-!
# The map of kernel pairs of a square

A square of edges from `f'` to `f` in a quasicategory maps a kernel pair of `f'` to a kernel pair
of `f`, together with the diagonals: the triangles of the kernel pairs and of the diagonals are the
ends of prisms.  If the square is a pullback square, so are the squares on the first projections and
on the diagonals.

## Main results

* `ComplementaryLemmas.exists_kernelPairMap`: the squares and prisms of the map of kernel pairs.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FoundationalLemmas.Spectrification

namespace ComplementaryLemmas

variable {X : SSet.{u}}

/-- Simplices of the cube are equal when their coordinates are. -/
theorem unitCube_ext {n : ℕ} {a b : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋n⦌}
    (h : ∀ l, stdSimplex.asOrderHom a.1.1 l = stdSimplex.asOrderHom b.1.1 l ∧
      stdSimplex.asOrderHom a.1.2 l = stdSimplex.asOrderHom b.1.2 l ∧
      stdSimplex.asOrderHom a.2 l = stdSimplex.asOrderHom b.2 l) : a = b :=
  Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (h l).1)
    (SSet.stdSimplex.ext _ _ fun l => (h l).2.1)) (SSet.stdSimplex.ext _ _ fun l => (h l).2.2)

/-- An edge of the interval. -/
abbrev chain₁ (a b : Fin 2) (h : a ≤ b := by decide) : (Δ[1] : SSet.{u}) _⦋1⦌ :=
  stdSimplex.edge 1 a b h

/-- Cylinders of two kernel pairs over a square `g`, joined by a family of squares. -/
structure CylinderMap {x' y' x y : X _⦋0⦌} {f' : Edge x' y'} {f : Edge x y} (K' : KernelPair f')
    (K : KernelPair f) (g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (Ψ : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) : Prop where
  map : ∀ d (i j s t : (Δ[1] : SSet.{u}).obj d),
    ((∀ l, stdSimplex.asOrderHom i l = 1) ∨ (∀ l, stdSimplex.asOrderHom j l = 1) ∨
      ∀ l, stdSimplex.asOrderHom s l = 0) →
        Ψ.app d (((i, j), s), t) = g.app d (t, minTime.app d (i, j))
  τ₁ : Ψ.app _ (((chain₂ 0 0 1, chain₂ 0 1 1), chain₂ 1 1 1), chain₂ 0 0 0) = K'.τ₁.simplex ∧
    Ψ.app _ (((chain₂ 0 0 1, chain₂ 0 1 1), chain₂ 1 1 1), chain₂ 1 1 1) = K.τ₁.simplex
  τ₂ : Ψ.app _ (((chain₂ 0 1 1, chain₂ 0 0 1), chain₂ 1 1 1), chain₂ 0 0 0) = K'.τ₂.simplex ∧
    Ψ.app _ (((chain₂ 0 1 1, chain₂ 0 0 1), chain₂ 1 1 1), chain₂ 1 1 1) = K.τ₂.simplex
  diag₁ : Ψ.app _ (((chain₂ 0 0 0, chain₂ 0 0 1), chain₂ 0 1 1), chain₂ 0 0 0) =
      K'.diag₁.simplex ∧
    Ψ.app _ (((chain₂ 0 0 0, chain₂ 0 0 1), chain₂ 0 1 1), chain₂ 1 1 1) = K.diag₁.simplex
  diag₂ : Ψ.app _ (((chain₂ 0 0 1, chain₂ 0 0 0), chain₂ 0 1 1), chain₂ 0 0 0) =
      K'.diag₂.simplex ∧
    Ψ.app _ (((chain₂ 0 0 1, chain₂ 0 0 0), chain₂ 0 1 1), chain₂ 1 1 1) = K.diag₂.simplex
  id₁ : Ψ.app _ (((chain₂ 0 0 0, chain₂ 0 1 1), chain₂ 0 0 1), chain₂ 0 0 0) =
      (Edge.CompStruct.idCompId x').simplex ∧
    Ψ.app _ (((chain₂ 0 0 0, chain₂ 0 1 1), chain₂ 0 0 1), chain₂ 1 1 1) =
      (Edge.CompStruct.idCompId x).simplex
  id₂ : Ψ.app _ (((chain₂ 0 1 1, chain₂ 0 0 0), chain₂ 0 0 1), chain₂ 0 0 0) =
      (Edge.CompStruct.idCompId x').simplex ∧
    Ψ.app _ (((chain₂ 0 1 1, chain₂ 0 0 0), chain₂ 0 0 1), chain₂ 1 1 1) =
      (Edge.CompStruct.idCompId x).simplex

variable {x' y' x y : X _⦋0⦌} {f' : Edge x' y'} {f : Edge x y} {u : Edge x' x} {v : Edge y' y}

/-- Over every square of edges two kernel pairs have cylinders joined by a family of squares. -/
theorem exists_kernelPairCylinderMap [Quasicategory X] {S : EdgeSquare f' f u v}
    {g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (hg : S.IsMap g) (K' : KernelPair f') (K : KernelPair f) :
    ∃ Ψ, CylinderMap K' K g Ψ := by
  obtain ⟨F', hF', h₁', h₂', h₃', h₄'⟩ := exists_kernelPairCylinder K'
  obtain ⟨F, hF, h₁, h₂, h₃, h₄⟩ := exists_kernelPairCylinder K
  have key : ∀ (i : Fin 2) (a : X _⦋1⦌) (_ : g.app _ (unitSquareEdge i 0 i 1 le_rfl).edge = a)
      (d : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj d),
      (SSet.yonedaEquiv.symm a).app d e = g.app d (endSimplex d i, e) := by
    rintro i _ rfl d e
    refine congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X => φ.app d e) (?_ : _ =
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ g)
    refine (Equiv.symm_apply_eq _).2 (congrArg (g.app _) (Prod.ext ?_ ?_)) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases l <;> rfl
  have e₀ := key 0 f'.edge (((unitSquareTriangle 0 1).map g).d₂.symm.trans
    ((congrArg (X.δ 2) hg.1).trans S.lower.d₂))
  have e₁ := key 1 f.edge (((unitSquareTriangle 1 0).map g).d₀.symm.trans
    ((congrArg (X.δ 0) hg.2).trans S.upper.d₀))
  have hmem : ∀ {d : SimplexCategoryᵒᵖ} {p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d}
      {s : (Δ[1] : SSet.{u}).obj d},
      (p, s) ∈ (squareCospan.unionProd intervalStart).obj d → ∀ l, stdSimplex.asOrderHom p.1 l = 1 ∨
        stdSimplex.asOrderHom p.2 l = 1 ∨ stdSimplex.asOrderHom s l = 0 := fun {d p s} h l => by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h | h
    exacts [Or.inr (Or.inr (h l)), Or.inl (h l), Or.inr (Or.inl (h l))]
  have hpb : IsPullbackMap (ι₁ ≫ F) :=
    (NerveSquare.isPullbackSquare_congr (τ₁ := K.τ₁) (τ₂ := K.τ₂)
      (σ₁ := (unitSquareTriangle 0 1).map (ι₁ ≫ F)) (σ₂ := (unitSquareTriangle 1 0).map (ι₁ ≫ F))
      (h₁.symm.trans (congrArg (F.app _) (unitCube_ext (by decide))))
      (h₂.symm.trans (congrArg (F.app _) (unitCube_ext (by decide))))).1 K.isPullback
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩ := exists_cylinderMap (lift (snd _ _) (fst _ _ ≫ minTime) ≫ g) F' F
    (fun d p s h => (hF' d p.1 p.2 s (hmem h)).trans (e₀ d _))
    (fun d p s h => (hF d p.1 p.2 s (hmem h)).trans (e₁ d _)) hpb
  have hv₀ : ∀ k, Ψ.app _ (k, chain₂ 0 0 0) = F'.app _ k := fun k =>
    (congrArg (Ψ.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl) :
      (k, chain₂ 0 0 0) = (k, endSimplex _ 0))).trans
        (congrArg (fun φ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X => φ.app (op ⦋2⦌) k) hΨ₀)
  have hv₁ : ∀ k, Ψ.app _ (k, chain₂ 1 1 1) = F.app _ k := fun k =>
    (congrArg (Ψ.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl) :
      (k, chain₂ 1 1 1) = (k, endSimplex _ 1))).trans
        (congrArg (fun φ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X => φ.app (op ⦋2⦌) k) hΨ₁)
  have hid : ∀ {a b : X _⦋0⦌} (e : Edge a b) (r : (Δ[1] : SSet.{u}) _⦋2⦌)
      (_ : ∀ l, stdSimplex.asOrderHom r l = 0), (SSet.yonedaEquiv.symm e.edge).app _ r =
        (Edge.CompStruct.idCompId a).simplex := by
    intro a b e r hr
    obtain rfl : r = (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1
        (SSet.yonedaEquiv (𝟙 _)))) :=
      SSet.stdSimplex.ext _ _ fun l => (hr l).trans (by fin_cases l <;> rfl)
    refine ((σ_naturality_apply _ 0 _).trans (congrArg (X.σ 0) ((σ_naturality_apply _ 0 _).trans
      (congrArg (X.σ 0) ((δ_naturality_apply _ 1 _).trans ((congrArg (X.δ 1)
        (SSet.yonedaEquiv.apply_symm_apply e.edge)).trans e.src_eq)))))).trans ?_
    exact (Edge.CompStruct.idCompId_simplex a).symm
  refine ⟨Ψ, fun d i j s t h => ?_, ⟨(hv₀ _).trans h₁', (hv₁ _).trans h₁⟩,
    ⟨(hv₀ _).trans h₂', (hv₁ _).trans h₂⟩, ⟨(hv₀ _).trans h₃', (hv₁ _).trans h₃⟩,
    ⟨(hv₀ _).trans h₄', (hv₁ _).trans h₄⟩,
    ⟨((hv₀ _).trans (hF' _ _ _ _ (by decide))).trans (hid f' _ (by decide)),
      ((hv₁ _).trans (hF _ _ _ _ (by decide))).trans (hid f _ (by decide))⟩,
    ((hv₀ _).trans (hF' _ _ _ _ (by decide))).trans (hid f' _ (by decide)),
      ((hv₁ _).trans (hF _ _ _ _ (by decide))).trans (hid f _ (by decide))⟩
  refine hΨ d (i, j) s t ((Subcomplex.mem_unionProd_iff _ _ _).2 ?_)
  rcases h with h | h | h
  exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]

/-- **A square of edges maps their kernel pairs.** -/
theorem exists_kernelPairMap [Quasicategory X] (S : EdgeSquare f' f u v) (K' : KernelPair f')
    (K : KernelPair f) :
    ∃ (w : Edge K'.pt K.pt) (P₁ : EdgeSquare K'.π₁ K.π₁ w u) (P₂ : EdgeSquare K'.π₂ K.π₂ w u)
      (H : EdgeSquare K'.h K.h w v) (D : EdgeSquare K'.diag K.diag u w)
      (I₁ I₂ : EdgeSquare (.id x') (.id x) u u),
      IsEdgePrism K'.τ₁ K.τ₁ P₁ S H ∧ IsEdgePrism K'.τ₂ K.τ₂ P₂ S H ∧
        IsEdgePrism K'.diag₁ K.diag₁ D P₁ I₁ ∧ IsEdgePrism K'.diag₂ K.diag₂ D P₂ I₂ ∧
        IsEdgePrism (.idCompId x') (.idCompId x) (.refl u) (.refl u) I₁ ∧
        IsEdgePrism (.idCompId x') (.idCompId x) (.refl u) (.refl u) I₂ ∧
        (IsPullbackSquare S.lower S.upper →
          IsPullbackSquare P₁.lower P₁.upper ∧ IsPullbackSquare D.lower D.upper) := by
  obtain ⟨g, hg⟩ := S.exists_isMap
  obtain ⟨Ψ, hΨ⟩ := exists_kernelPairCylinderMap hg K' K
  -- the edges of the family in the direction of time
  have ht : ∀ (e : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋1⦌), True := fun _ => trivial
  have hu : g.app _ (chain₁ 0 1, chain₁ 0 0) = u.edge := by
    refine Eq.trans ?_ (((unitSquareTriangle 1 0).map g).d₂.symm.trans
      ((congrArg (X.δ 2) hg.2).trans S.upper.d₂))
    rfl
  have hv : g.app _ (chain₁ 0 1, chain₁ 1 1) = v.edge := by
    refine Eq.trans ?_ (((unitSquareTriangle 0 1).map g).d₀.symm.trans
      ((congrArg (X.δ 0) hg.1).trans S.lower.d₀))
    rfl
  have face : ∀ {a : X _⦋2⦌} {k : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋2⦌}
      {t : (Δ[1] : SSet.{u}) _⦋2⦌} (_ : Ψ.app _ (k, t) = a) (i : Fin 3)
      {e : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋1⦌} {r : (Δ[1] : SSet.{u}) _⦋1⦌}
      (_ : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).δ i k = e) (_ : (Δ[1] : SSet.{u}).δ i t = r),
      Ψ.app _ (e, r) = X.δ i a := by
    rintro _ k t rfl i _ _ rfl rfl
    exact δ_naturality_apply Ψ i ((k, t) : ((((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1]) _⦋2⦌)
  have side : ∀ (k : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
      {r : (Δ[1] : SSet.{u}) _⦋1⦌}
      (_ : (∀ l, stdSimplex.asOrderHom k.1.1 l = 1) ∨ (∀ l, stdSimplex.asOrderHom k.1.2 l = 1) ∨
        ∀ l, stdSimplex.asOrderHom k.2 l = 0) (_ : minTime.app _ k.1 = r),
      Ψ.app _ (k, chain₁ 0 1) = g.app _ (chain₁ 0 1, r) := by
    rintro k _ h rfl
    exact hΨ.map _ k.1.1 k.1.2 k.2 _ h
  have ext₁ : ∀ {a b : (Δ[1] : SSet.{u}) _⦋1⦌} (_ : ∀ l, stdSimplex.asOrderHom a l =
      stdSimplex.asOrderHom b l), a = b := fun h => SSet.stdSimplex.ext _ _ h
  have start : ∀ (i : Fin 2) (t : (Δ[1] : SSet.{u}) _⦋1⦌) {p q : X _⦋0⦌} (e : Edge p q)
      (_ : Ψ.app _ (((chain₁ 0 0, chain₁ 0 1), chain₁ 1 1), t) = e.edge)
      (_ : (Δ[1] : SSet.{u}).δ i (chain₁ 0 1) = (Δ[1] : SSet.{u}).δ 1 t),
      X.δ i (Ψ.app _ (((chain₁ 0 0, chain₁ 0 0), chain₁ 1 1), chain₁ 0 1)) = p := by
    intro i t p q e he ht
    refine (δ_naturality_apply Ψ i ((((chain₁ 0 0, chain₁ 0 0), chain₁ 1 1), chain₁ 0 1) :
      ((((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1]) _⦋1⦌)).symm.trans (Eq.trans ?_
        ((δ_naturality_apply Ψ 1 ((((chain₁ 0 0, chain₁ 0 1), chain₁ 1 1), t) :
          ((((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1]) _⦋1⦌)).trans
            ((congrArg (X.δ 1) he).trans e.src_eq)))
    exact congrArg (Ψ.app _) (Prod.ext (unitCube_ext fun l => by fin_cases i <;> fin_cases l <;>
      exact ⟨rfl, rfl, rfl⟩) ht)
  have hπ' := (face hΨ.τ₁.1 2 (e := ((chain₁ 0 0, chain₁ 0 1), chain₁ 1 1)) (r := chain₁ 0 0)
    (unitCube_ext (by decide)) (ext₁ (by decide))).trans K'.τ₁.d₂
  have hπ := (face hΨ.τ₁.2 2 (e := ((chain₁ 0 0, chain₁ 0 1), chain₁ 1 1)) (r := chain₁ 1 1)
    (unitCube_ext (by decide)) (ext₁ (by decide))).trans K.τ₁.d₂
  let w : Edge K'.pt K.pt :=
    Edge.mk (Ψ.app _ (((chain₁ 0 0, chain₁ 0 0), chain₁ 1 1), chain₁ 0 1))
      (start 1 _ K'.π₁ hπ' (SSet.stdSimplex.ext _ _ (by decide)))
      (start 0 _ K.π₁ hπ (SSet.stdSimplex.ext _ _ (by decide)))
  obtain ⟨P₁, hP₁⟩ := exists_stripSquare (f' := K'.π₁) (f := K.π₁) (u := w) (v := u) Ψ
    ((chain₁ 0 0, chain₁ 0 1), chain₁ 1 1)
    ((face hΨ.τ₁.1 2 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K'.τ₁.d₂)
    ((face hΨ.τ₁.2 2 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K.τ₁.d₂)
    (congrArg (fun k => Ψ.app _ (k, chain₁ 0 1)) (unitCube_ext (by decide)))
    ((side _ (by decide) (ext₁ (by decide))).trans hu)
  obtain ⟨P₂, hP₂⟩ := exists_stripSquare (f' := K'.π₂) (f := K.π₂) (u := w) (v := u) Ψ
    ((chain₁ 0 1, chain₁ 0 0), chain₁ 1 1)
    ((face hΨ.τ₂.1 2 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K'.τ₂.d₂)
    ((face hΨ.τ₂.2 2 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K.τ₂.d₂)
    (congrArg (fun k => Ψ.app _ (k, chain₁ 0 1)) (unitCube_ext (by decide)))
    ((side _ (by decide) (ext₁ (by decide))).trans hu)
  obtain ⟨H, hH⟩ := exists_stripSquare (f' := K'.h) (f := K.h) (u := w) (v := v) Ψ
    ((chain₁ 0 1, chain₁ 0 1), chain₁ 1 1)
    ((face hΨ.τ₁.1 1 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K'.τ₁.d₁)
    ((face hΨ.τ₁.2 1 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K.τ₁.d₁)
    (congrArg (fun k => Ψ.app _ (k, chain₁ 0 1)) (unitCube_ext (by decide)))
    ((side _ (by decide) (ext₁ (by decide))).trans hv)
  obtain ⟨D, hD⟩ := exists_stripSquare (f' := K'.diag) (f := K.diag) (u := u) (v := w) Ψ
    ((chain₁ 0 0, chain₁ 0 0), chain₁ 0 1)
    ((face hΨ.diag₁.1 2 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K'.diag₁.d₂)
    ((face hΨ.diag₁.2 2 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K.diag₁.d₂)
    ((side _ (by decide) (ext₁ (by decide))).trans hu)
    (congrArg (fun k => Ψ.app _ (k, chain₁ 0 1)) (unitCube_ext (by decide)))
  obtain ⟨I₁, hI₁⟩ := exists_stripSquare (f' := .id x') (f := .id x) (u := u) (v := u) Ψ
    ((chain₁ 0 0, chain₁ 0 1), chain₁ 0 1)
    ((face hΨ.diag₁.1 1 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K'.diag₁.d₁)
    ((face hΨ.diag₁.2 1 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K.diag₁.d₁)
    ((side _ (by decide) (ext₁ (by decide))).trans hu)
    ((side _ (by decide) (ext₁ (by decide))).trans hu)
  obtain ⟨I₂, hI₂⟩ := exists_stripSquare (f' := .id x') (f := .id x) (u := u) (v := u) Ψ
    ((chain₁ 0 1, chain₁ 0 0), chain₁ 0 1)
    ((face hΨ.diag₂.1 1 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K'.diag₂.d₁)
    ((face hΨ.diag₂.2 1 (unitCube_ext (by decide)) (ext₁ (by decide))).trans K.diag₂.d₁)
    ((side _ (by decide) (ext₁ (by decide))).trans hu)
    ((side _ (by decide) (ext₁ (by decide))).trans hu)
  -- the given square and the degenerate squares in the family
  have hS : ∀ b : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋1⦌,
      ((∀ l, stdSimplex.asOrderHom b.1.1 l = 1) ∨ ∀ l, stdSimplex.asOrderHom b.1.2 l = 1) →
      (∀ l, min (stdSimplex.asOrderHom b.1.1 l) (stdSimplex.asOrderHom b.1.2 l) = l) →
      S.IsMap (cylinderStrip b ≫ Ψ) := by
    intro b h hb
    have e : cylinderStrip b ≫ Ψ = g := by
      ext d ⟨t, e⟩
      refine (hΨ.map d _ _ _ t ?_).trans (congrArg (g.app d) (Prod.ext rfl ?_))
      · exact h.imp (fun h l => h _) fun h => Or.inl fun l => h _
      · exact SSet.stdSimplex.ext _ _ fun l => hb _
    rwa [e]
  have hrefl : ∀ n : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋1⦌,
      ((∀ l, stdSimplex.asOrderHom n.1.1 l = 1) ∨ (∀ l, stdSimplex.asOrderHom n.1.2 l = 1) ∨
        ∀ l, stdSimplex.asOrderHom n.2 l = 0) →
      (∀ l, min (stdSimplex.asOrderHom n.1.1 l) (stdSimplex.asOrderHom n.1.2 l) = 0) →
      (EdgeSquare.refl u).IsMap (cylinderStrip n ≫ Ψ) := by
    intro n h hn
    have e : cylinderStrip n ≫ Ψ = lift (fst _ _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ g := by
      ext d ⟨t, e⟩
      refine (hΨ.map d _ _ _ t ?_).trans (congrArg (g.app d) (Prod.ext rfl ?_))
      · exact h.imp (fun h l => h _) (Or.imp (fun h l => h _) fun h l => h _)
      · exact SSet.stdSimplex.ext _ _ fun l => hn _
    rw [e]
    have key : ∀ (i : Fin 2) (r : (Δ[1] : SSet.{u}) _⦋2⦌)
        (_ : ∀ l, stdSimplex.asOrderHom r l = i.predAbove l),
        g.app _ (r, chain₂ 0 0 0) = X.σ i u.edge := fun i r hr => by
      refine Eq.trans (congrArg (g.app _) (Prod.ext ?_ ?_)) ((σ_naturality_apply g i
        ((chain₁ 0 1, chain₁ 0 0) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌)).trans
          (congrArg (X.σ i) hu)) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
      · exact (hr l).trans (by fin_cases i <;> fin_cases l <;> rfl)
      · fin_cases i <;> fin_cases l <;> rfl
    refine ⟨?_, ?_⟩
    · refine (congrArg (g.app _) (?_ : _ = (chain₂ 0 0 1, chain₂ 0 0 0))).trans
        ((key 0 (chain₂ 0 0 1) (by decide)).trans (Edge.CompStruct.idComp_simplex u).symm)
      exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    · refine (congrArg (g.app _) (?_ : _ = (chain₂ 0 1 1, chain₂ 0 0 0))).trans
        ((key 1 (chain₂ 0 1 1) (by decide)).trans (Edge.CompStruct.compId_simplex u).symm)
      exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  refine ⟨w, P₁, P₂, H, D, I₁, I₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .of_cylinder Ψ hΨ.τ₁.1 hΨ.τ₁.2 rfl (unitCube_ext (by decide))
      (unitCube_ext (by decide)) hP₁ (hS _ (by decide) (by decide)) hH
  · exact .of_cylinder Ψ hΨ.τ₂.1 hΨ.τ₂.2 rfl (unitCube_ext (by decide))
      (unitCube_ext (by decide)) hP₂ (hS _ (by decide) (by decide)) hH
  · exact .of_cylinder Ψ hΨ.diag₁.1 hΨ.diag₁.2 (unitCube_ext (by decide)) (unitCube_ext (by decide))
      (unitCube_ext (by decide)) hD hP₁ hI₁
  · exact .of_cylinder Ψ hΨ.diag₂.1 hΨ.diag₂.2 (unitCube_ext (by decide)) (unitCube_ext (by decide))
      (unitCube_ext (by decide)) hD hP₂ hI₂
  · exact .of_cylinder Ψ hΨ.id₁.1 hΨ.id₁.2 rfl (unitCube_ext (by decide)) rfl
      (hrefl _ (by decide) (by decide)) (hrefl _ (by decide) (by decide)) hI₁
  · exact .of_cylinder Ψ hΨ.id₂.1 hΨ.id₂.2 rfl (unitCube_ext (by decide)) rfl
      (hrefl _ (by decide) (by decide)) (hrefl _ (by decide) (by decide)) hI₂
  intro hpb
  have hcongr : ∀ {p a b c : X _⦋0⦌} {π₁ : Edge p a} {f₁ : Edge a c} {π₂ : Edge p b} {f₂ : Edge b c}
      {h : Edge p c} {τ₁ : Edge.CompStruct π₁ f₁ h} {τ₂ : Edge.CompStruct π₂ f₂ h}
      (_ : IsPullbackSquare τ₁ τ₂) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
      (_ : z.app _ (unitSquareTriangle 0 1).simplex = τ₁.simplex)
      (_ : z.app _ (unitSquareTriangle 1 0).simplex = τ₂.simplex), IsPullbackMap z :=
    fun h z h₁ h₂ => (NerveSquare.isPullbackSquare_congr (σ₁ := (unitSquareTriangle 0 1).map z)
      (σ₂ := (unitSquareTriangle 1 0).map z) h₁.symm h₂.symm).1 h
  have hval : (∀ r : Fin 2, stdSimplex.asOrderHom (chain₁.{u} 0 0) r = 0) ∧
      (∀ r : Fin 2, stdSimplex.asOrderHom (chain₁.{u} 0 1) r = r) ∧
      ∀ r : Fin 2, stdSimplex.asOrderHom (chain₁.{u} 1 1) r = 1 := by decide
  have hP : IsPullbackMap (cylinderStrip ((chain₁ 0 0, chain₁ 0 1), chain₁ 1 1) ≫ Ψ) := by
    have key := isPullbackMap_cubeSide (W := ι₁ ▷ Δ[1] ≫ Ψ)
      (hcongr K'.isPullback _ (Eq.trans (congrArg (Ψ.app _) (Prod.ext (unitCube_ext (by decide))
        (SSet.stdSimplex.ext _ _ (by decide)))) hΨ.τ₁.1) (Eq.trans (congrArg (Ψ.app _) (Prod.ext
          (unitCube_ext (by decide)) (SSet.stdSimplex.ext _ _ (by decide)))) hΨ.τ₂.1))
      (hcongr K.isPullback _ (Eq.trans (congrArg (Ψ.app _) (Prod.ext (unitCube_ext (by decide))
        (SSet.stdSimplex.ext _ _ (by decide)))) hΨ.τ₁.2) (Eq.trans (congrArg (Ψ.app _) (Prod.ext
          (unitCube_ext (by decide)) (SSet.stdSimplex.ext _ _ (by decide)))) hΨ.τ₂.2))
      (by
        have e : cubeSide 1 ≫ ι₁ ▷ Δ[1] ≫ Ψ = g := by
          ext d ⟨t, j⟩
          refine (hΨ.map d _ _ _ t (Or.inl fun _ => rfl)).trans
            (congrArg (g.app d) (Prod.ext rfl ?_))
          exact SSet.stdSimplex.ext _ _ fun l => min_eq_right (Fin.le_last _)
        rw [e]
        exact hg.isPullbackSquare_iff.1 hpb)
    refine (congrArg IsPullbackMap ?_).mp key
    ext d ⟨t, j⟩
    refine congrArg (Ψ.app d) (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_
    exacts [(hval.1 _).symm, (hval.2.1 _).symm, (hval.2.2 _).symm]
  refine ⟨hP₁.isPullbackSquare_iff.2 hP, hD.isPullbackSquare_iff.2 ?_⟩
  have hu' : IsPullbackMap (snd _ _ ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ g) :=
    isPullbackSquare_snd _
  let V : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X :=
    lift (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (fst _ _ ≫ fst _ _)) (snd _ _))
      (fst _ _ ≫ snd _ _) ≫ Ψ
  have key := isPullbackMap_cubeSide (W := V) ((congrArg IsPullbackMap ?_).mp hu')
    ((congrArg IsPullbackMap ?_).mp ((isPullbackSquare_transposition_iff _).2 hP))
    ((congrArg IsPullbackMap ?_).mp hu')
  · rw [← isPullbackSquare_transposition_iff]
    refine (congrArg IsPullbackMap ?_).mp key
    ext d ⟨s, t⟩
    refine congrArg (Ψ.app d) (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_
    exacts [(hval.1 _).symm, (hval.1 _).symm, (hval.2.1 _).symm]
  · ext d ⟨j, t⟩
    refine ((hΨ.map d (endSimplex d 0) j (endSimplex d 0) t (Or.inr (Or.inr fun _ => rfl))).trans
      (congrArg (g.app d) (Prod.ext rfl ?_))).symm
    exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.zero_le _)
  · ext d ⟨j, t⟩
    refine congrArg (Ψ.app d) (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_
    exacts [hval.1 _, hval.2.1 _, hval.2.2 _]
  · ext d ⟨s, t⟩
    refine ((hΨ.map d (endSimplex d 0) (endSimplex d 1) s t (Or.inr (Or.inl fun _ => rfl))).trans
      (congrArg (g.app d) (Prod.ext rfl ?_))).symm
    exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.zero_le _)

end ComplementaryLemmas
