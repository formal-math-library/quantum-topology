/-
Čech cohomology of line bundles on `Y_1`.
-/
import Canon.Lemmas.Algebra.Homology.TwoSupportCech
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Bubble.LineSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardAt

/-!
# Čech cohomology of line bundles on `Y_1`, with weights

The derived pushforward to a point of a line bundle of degree `m` and weight `η` on `Y_1` has in
weight `k`, in degree zero, a line for each `0 ≤ j ≤ m` and, in degree one, a line for each
`m < j < 0` with `η + j * (w 0 - w 1) = k`, and nothing else.  So the structure sheaf gives one
line of weight zero, the tautological bundle nothing, its dual the weights `-w 0` and `-w 1`, and
its square one line of weight `w 0 + w 1` in degree one.

## Main results

* `CautisKamnitzer.IsLineOfDegree.nonempty_cohomology_zero`,
  `CautisKamnitzer.IsLineOfDegree.nonempty_cohomology_one`,
  `CautisKamnitzer.IsLineOfDegree.isZero_cohomology`
* `CautisKamnitzer.finrank_lineCohomology_lineData_sq` and its three companions: the examples.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

namespace AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}

/-- The values of a sheaf over the intersections of charts times an open, in one weight. -/
abbrev valueSystem (M : (X.prod Y).Modules) (A : Y.Site) : Finset ι ⥤ ModuleCat.{0} ℂ :=
  (sndSystem chartPos fun hS h => chartPos_mono hS h).obj M ⋙ evalAt A

/-- A section at a non-empty set as a value of the sheaf. -/
def valueAtSet (M : (X.prod Y).Modules) (A : Y.Site) {T : Finset ι} (hT : T.Nonempty) :
    (valueSystem M A).obj T →ₗ[ℂ] M.obj.obj (siteAt X Y (chartPos T) A) where
  toFun x := sndAt x hT
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [LinearOrder ι] in
/-- It is a bijection. -/
theorem bijective_valueAtSet (M : (X.prod Y).Modules) (A : Y.Site) {T : Finset ι}
    (hT : T.Nonempty) : Function.Bijective (valueAtSet M A hT) :=
  ⟨fun _ _ h => sndAt_ext fun _ => h, fun y => ⟨fun _ => y, rfl⟩⟩

omit [LinearOrder ι] in
/-- Restrictions between the sets act by restriction of the sheaf. -/
theorem valueAtSet_trans (M : (X.prod Y).Modules) (A : Y.Site) {T T' : Finset ι}
    (hT : T.Nonempty) (h : T ⊆ T') (x : (valueSystem M A).obj T) :
    valueAtSet M A (hT.mono h) (FinsetComplex.trans (valueSystem M A) h x) =
      M.obj.map (siteHom (chartPos_mono hT h) (𝟙 A)) (valueAtSet M A hT x) :=
  sndTrans_apply _ (fun hS h => chartPos_mono hS h) M h hT (hT.mono h) _ x

/-- **The values of the pushforward** are the cohomology of the ordered complex of values. -/
theorem nonempty_homology_pushforwardSnd_at (M : (X.prod Y).Modules) (A : Y.Site) (q : ℕ) :
    Nonempty ((evalAt A).obj ((DerivedCategory.homologyFunctor Y.Modules (q : ℤ)).obj
        ((derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M))) ≅
      (FinsetComplex.complex (valueSystem M A)).homology q) := by
  obtain ⟨i⟩ := nonempty_homology_pushforwardSnd_iso M q rfl
  let K := FinsetComplex.complex ((sndSystem (X := X) (Y := Y) chartPos
    fun hS h => chartPos_mono hS h).obj M)
  let F := evalAt A
  exact ⟨F.mapIso i ≪≫ ((K.sc q).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ q).mapIso (FinsetComplex.mapIso _ F)⟩

end AlgebraicGeometry.GradedRingDiagram

namespace CautisKamnitzer

variable {N : ℕ} {hn : 1 ≤ N} {d : ℤ} {w : Fin 2 → ℤ} [ord : LinearOrder (Fin 1 → Fin 2)]

/-- The part of weight `k` of the cohomology in degree `q` of data on `Y_1`: the pushforward to
a point. -/
abbrev lineCohomology {κ : Type} (S : (chartDiagram hn d w).Subquotient κ) (q : ℤ) (k : ℤ) :
    ModuleCat.{0} ℂ :=
  (evalAt (⟨PUnit.unit, k⟩ : point.Site)).obj
    ((DerivedCategory.homologyFunctor point.Modules q).obj
      ((derivedPushforwardSnd (chartDiagram hn d w) point).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (S.pullbackSpan (Map.fst (chartDiagram hn d w) point)).toModule)))

/-- The values of the pulled back data over the sets of charts, in weight `k`. -/
def lineSystem {κ : Type} (S : (chartDiagram hn d w).Subquotient κ) (k : ℤ) :
    Finset (Fin 1 → Fin 2) ⥤ ModuleCat.{0} ℂ :=
  valueSystem (X := chartDiagram hn d w)
    (S.pullbackSpan (Map.fst (chartDiagram hn d w) point)).toModule ⟨PUnit.unit, k⟩

/-- A value over a non-empty set of charts as a section of the pulled back data. -/
def lineValue {κ : Type} (S : (chartDiagram hn d w).Subquotient κ) (k : ℤ)
    {T : Finset (Fin 1 → Fin 2)} (hT : T.Nonempty) :
    (lineSystem S k).obj T →ₗ[ℂ]
      (S.pullbackSpan (Map.fst (chartDiagram hn d w) point)).toModule.obj.obj
        ⟨(chartPos T, PUnit.unit), k⟩ :=
  valueAtSet (X := chartDiagram hn d w)
    (S.pullbackSpan (Map.fst (chartDiagram hn d w) point)).toModule ⟨PUnit.unit, k⟩ hT

variable {κ : Type} [Fintype κ] {S : (chartDiagram hn d w).Subquotient κ} {m η : ℤ}

omit [Fintype κ] ord in
/-- Restrictions act on these sections by restriction. -/
theorem lineValue_trans (k : ℤ) {T T' : Finset (Fin 1 → Fin 2)} (hT : T.Nonempty) (h : T ⊆ T')
    (x : (lineSystem S k).obj T) :
    lineValue S k (hT.mono h) (FinsetComplex.trans (lineSystem S k) h x) =
      (S.pullbackSpan (Map.fst (chartDiagram hn d w) point)).toModule.obj.map
        (siteHom (Y := point) (chartPos_mono hT h) (𝟙 (⟨PUnit.unit, k⟩ : point.Site)))
        (lineValue S k hT x) :=
  valueAtSet_trans (X := chartDiagram hn d w)
    (S.pullbackSpan (Map.fst (chartDiagram hn d w) point)).toModule ⟨PUnit.unit, k⟩ hT h x

omit [Fintype κ] in
/-- The cohomology is that of their ordered complex. -/
theorem nonempty_lineCohomology_iso (k : ℤ) (q : ℕ) :
    Nonempty (lineCohomology S (q : ℤ) k ≅
      (FinsetComplex.complex (lineSystem S k)).homology q) :=
  nonempty_homology_pushforwardSnd_at _ _ q

omit ord in
/-- The open of one chart. -/
theorem chartPos_singleton (c : Fin 2) :
    chartPos ({fun _ => c} : Finset (Fin 1 → Fin 2)) = lineOpen c :=
  chartPos_of_nonempty (Finset.singleton_nonempty _)

omit ord in
/-- The open of both charts. -/
theorem chartPos_of_forall_mem {T : Finset (Fin 1 → Fin 2)} (hT : ∀ v, v ∈ T) :
    chartPos T = lineOverlap := by
  rw [Finset.eq_univ_of_forall hT]
  exact chartPos_of_nonempty Finset.univ_nonempty

/-- The values of data of degree `m` and weight `η` form a system on two indices, with monomials. -/
theorem IsLineOfDegree.exists_monomialSystem (h : IsLineOfDegree hn d w S m η) (k : ℤ) :
    ∃ (a b : Fin 1 → Fin 2),
      FinsetComplex.IsSupportedOnPair (lineSystem S k) a b ∧
      (∀ v, v = a ∨ v = b) ∧
      (a = (fun _ => 0) ∧ b = (fun _ => 1) ∨ a = (fun _ => 1) ∧ b = fun _ => 0) ∧
      ∃ ψ : ∀ T : Finset (Fin 1 → Fin 2), (lineSystem S k).obj T →ₗ[ℂ] ℤ →₀ ℂ,
        (∀ T, T.Nonempty → Function.Injective (ψ T) ∧ LinearMap.range (ψ T) =
          Finsupp.supported ℂ ℂ (sectionExponents w m η k (chartPos T))) ∧
        ∀ {T T' : Finset (Fin 1 → Fin 2)} (_ : T.Nonempty) (hT : T ⊆ T') x,
          ψ T' (FinsetComplex.trans (lineSystem S k) hT x) = ψ T x := by
  classical
  obtain ⟨ψ, hψ, hnat⟩ := h.exists_monomialMap
  let Φ (T : Finset (Fin 1 → Fin 2)) : (lineSystem S k).obj T →ₗ[ℂ] ℤ →₀ ℂ :=
    if hT : T.Nonempty then ψ ⟨(chartPos T, PUnit.unit), k⟩ ∘ₗ lineValue S k hT else 0
  obtain ⟨a, b, hab, hcase⟩ : ∃ a b : Fin 1 → Fin 2, ord.lt a b ∧
      ((a = fun _ => 0) ∧ (b = fun _ => 1) ∨ (a = fun _ => 1) ∧ b = fun _ => 0) := by
    rcases @lt_or_gt_of_ne _ ord _ _
      (show (fun _ => (0 : Fin 2)) ≠ fun _ : Fin 1 => 1 by decide) with h | h
    · exact ⟨_, _, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h, Or.inr ⟨rfl, rfl⟩⟩
  have hpair : ∀ v, v = a ∨ v = b := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨a, b, ⟨hab, fun {T} _ hT => absurd (fun v _ => by
    rcases hpair v with rfl | rfl <;> simp) hT⟩, hpair, hcase,
    Φ, fun T hT => ?_, fun {T T'} hT hTT' x => ?_⟩
  · simp only [Φ, dif_pos hT]
    refine ⟨(hψ _).1.comp (bijective_valueAtSet _ _ hT).1, ?_⟩
    exact (LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (bijective_valueAtSet _ _ hT).2)).trans (hψ _).2
  · simp only [Φ, dif_pos hT, dif_pos (hT.mono hTT'), LinearMap.comp_apply, lineValue_trans k hT]
    exact hnat (siteHom (Y := point) (chartPos_mono hT hTT') (𝟙 (⟨PUnit.unit, k⟩ : point.Site)))
      ⟨chartPos_mono hT hTT', le_rfl⟩ Algebra.TensorProduct.one_def.symm (lineValue S k hT x)

/-- **Degree zero.** -/
theorem IsLineOfDegree.nonempty_cohomology_zero (h : IsLineOfDegree hn d w S m η) (k : ℤ) :
    Nonempty (lineCohomology S 0 k ≅
      ModuleCat.of ℂ (↥{j : ℤ | 0 ≤ j ∧ j ≤ m ∧ η + j * (w 0 - w 1) = k} →₀ ℂ)) := by
  classical
  obtain ⟨a, b, hsupp, hpair, hcase, ψ, hψ, hres⟩ := h.exists_monomialSystem k
  obtain ⟨i⟩ := nonempty_lineCohomology_iso (S := S) k 0
  obtain ⟨e⟩ := hsupp.nonempty_homology_zero_iso_finsupp
    (E := fun T => sectionExponents w m η k (chartPos T)) hψ hres
  have hset : sectionExponents w m η k (chartPos {a}) ∩ sectionExponents w m η k (chartPos {b}) =
      {j : ℤ | 0 ≤ j ∧ j ≤ m ∧ η + j * (w 0 - w 1) = k} := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [chartPos_singleton, chartPos_singleton]
      ext j
      simp [sectionExponents, lineOpen, funext_iff]
      tauto
  exact ⟨i ≪≫ e ≪≫ eqToIso (by rw [hset])⟩

/-- **Degree one.** -/
theorem IsLineOfDegree.nonempty_cohomology_one (h : IsLineOfDegree hn d w S m η) (k : ℤ) :
    Nonempty (lineCohomology S 1 k ≅
      ModuleCat.of ℂ (↥{j : ℤ | m < j ∧ j < 0 ∧ η + j * (w 0 - w 1) = k} →₀ ℂ)) := by
  classical
  obtain ⟨a, b, hsupp, hpair, hcase, ψ, hψ, hres⟩ := h.exists_monomialSystem k
  obtain ⟨i⟩ := nonempty_lineCohomology_iso (S := S) k 1
  obtain ⟨e⟩ := hsupp.nonempty_homology_one_iso_finsupp
    (E := fun T => sectionExponents w m η k (chartPos T)) hψ hres
  have hset (T : Finset (Fin 1 → Fin 2)) (hT : ∀ v, v ∈ T) :
      sectionExponents w m η k (chartPos T) \ (sectionExponents w m η k (chartPos {a})
        ∪ sectionExponents w m η k (chartPos {b})) =
      {j : ℤ | m < j ∧ j < 0 ∧ η + j * (w 0 - w 1) = k} := by
    rw [chartPos_of_forall_mem hT]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [chartPos_singleton, chartPos_singleton]
      ext j
      simp [sectionExponents, lineOpen, lineOverlap, funext_iff]
      omega
  exact ⟨i ≪≫ e ≪≫ eqToIso (by
    rw [hset _ fun v => by rcases hpair v with rfl | rfl <;> simp])⟩

/-- **Nothing else.** -/
theorem IsLineOfDegree.isZero_cohomology (h : IsLineOfDegree hn d w S m η) {q : ℤ}
    (hq : q < 0 ∨ 2 ≤ q) (k : ℤ) : IsZero (lineCohomology S q k) := by
  rcases hq with hq | hq
  · exact (evalAt (⟨PUnit.unit, k⟩ : point.Site)).map_isZero
      (isZero_homology_pushforwardSnd_of_neg _ hq)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
    obtain ⟨a, b, hsupp, -, -, -, -, -⟩ := h.exists_monomialSystem k
    obtain ⟨i⟩ := nonempty_lineCohomology_iso (S := S) k n
    exact (hsupp.isZero_homology_of_two_le (by omega)).of_iso i

/-- The dimensions in degree zero. -/
theorem IsLineOfDegree.finrank_cohomology_zero (h : IsLineOfDegree hn d w S m η) (k : ℤ) :
    Module.finrank ℂ (lineCohomology S 0 k) =
      ((Finset.Icc 0 m).filter fun j => η + j * (w 0 - w 1) = k).card := by
  obtain ⟨e⟩ := h.nonempty_cohomology_zero k
  have hset : {j : ℤ | 0 ≤ j ∧ j ≤ m ∧ η + j * (w 0 - w 1) = k} =
      ↑((Finset.Icc 0 m).filter fun j => η + j * (w 0 - w 1) = k) := by
    ext j
    simp [and_assoc]
  rw [e.toLinearEquiv.finrank_eq, hset, Module.finrank_finsupp_self]
  exact Fintype.card_coe _

/-- The dimensions in degree one. -/
theorem IsLineOfDegree.finrank_cohomology_one (h : IsLineOfDegree hn d w S m η) (k : ℤ) :
    Module.finrank ℂ (lineCohomology S 1 k) =
      ((Finset.Ioo m 0).filter fun j => η + j * (w 0 - w 1) = k).card := by
  obtain ⟨e⟩ := h.nonempty_cohomology_one k
  have hset : {j : ℤ | m < j ∧ j < 0 ∧ η + j * (w 0 - w 1) = k} =
      ↑((Finset.Ioo m 0).filter fun j => η + j * (w 0 - w 1) = k) := by
    ext j
    simp [and_assoc]
  rw [e.toLinearEquiv.finrank_eq, hset, Module.finrank_finsupp_self]
  exact Fintype.card_coe _

variable (hn d w)

/-- **The structure sheaf**: one line, of weight zero, in degree zero. -/
theorem finrank_lineCohomology_unit (k : ℤ) :
    Module.finrank ℂ (lineCohomology (Subquotient.unit (chartDiagram hn d w)) 0 k) =
        (if k = 0 then 1 else 0) ∧
      Module.finrank ℂ (lineCohomology (Subquotient.unit (chartDiagram hn d w)) 1 k) = 0 := by
  have h := isLineOfDegree_unit (hn := hn) (d := d) (w := w)
  rw [h.finrank_cohomology_zero, h.finrank_cohomology_one, Finset.Icc_self, Finset.Ioo_self,
    Finset.filter_singleton]
  refine ⟨?_, by simp⟩
  rcases eq_or_ne k 0 with rfl | hk <;> simp [*, eq_comm]

/-- **The tautological bundle**: nothing. -/
theorem finrank_lineCohomology_lineData (k : ℤ) :
    Module.finrank ℂ (lineCohomology (lineData hn d w 0) 0 k) = 0 ∧
      Module.finrank ℂ (lineCohomology (lineData hn d w 0) 1 k) = 0 := by
  have h := isLineOfDegree_lineData (hn := hn) (d := d) (w := w)
  rw [h.finrank_cohomology_zero, h.finrank_cohomology_one,
    show Finset.Icc (0 : ℤ) (-1) = ∅ from rfl, show Finset.Ioo (-1 : ℤ) 0 = ∅ from rfl]
  simp

/-- **The dual bundle**: the weights `-w 0` and `-w 1` in degree zero. -/
theorem finrank_lineCohomology_dualLineData (k : ℤ) :
    Module.finrank ℂ (lineCohomology (dualLineData hn d w 0) 0 k) =
        (if k = -w 0 then 1 else 0) + (if k = -w 1 then 1 else 0) ∧
      Module.finrank ℂ (lineCohomology (dualLineData hn d w 0) 1 k) = 0 := by
  have h := isLineOfDegree_dualLineData (hn := hn) (d := d) (w := w)
  rw [h.finrank_cohomology_zero, h.finrank_cohomology_one, Finset.card_filter,
    show Finset.Icc (0 : ℤ) 1 = {0, 1} from rfl, show Finset.Ioo (1 : ℤ) 0 = ∅ from rfl,
    Finset.sum_pair zero_ne_one]
  refine ⟨?_, by simp⟩
  simp only [zero_mul, add_zero, one_mul, show -w 0 + (w 0 - w 1) = -w 1 by ring, eq_comm]

/-- **The square of the tautological bundle**: one line, of weight `w 0 + w 1`, in degree one. -/
theorem finrank_lineCohomology_lineData_sq (k : ℤ) :
    Module.finrank ℂ (lineCohomology ((lineData hn d w 0).tensorSpan (lineData hn d w 0)) 0 k) = 0 ∧
      Module.finrank ℂ (lineCohomology ((lineData hn d w 0).tensorSpan (lineData hn d w 0)) 1 k) =
        (if k = w 0 + w 1 then 1 else 0) := by
  have h := (isLineOfDegree_lineData (hn := hn) (d := d) (w := w)).tensor
    (isLineOfDegree_lineData (hn := hn) (d := d) (w := w))
  rw [h.finrank_cohomology_zero, h.finrank_cohomology_one,
    show Finset.Icc (0 : ℤ) (-1 + -1) = ∅ from rfl, show Finset.Ioo (-1 + -1 : ℤ) 0 = {-1} from rfl,
    Finset.filter_singleton]
  refine ⟨by simp, ?_⟩
  rw [show w 0 + w 0 + -1 * (w 0 - w 1) = w 0 + w 1 by ring]
  split_ifs <;> simp_all

end CautisKamnitzer

end
