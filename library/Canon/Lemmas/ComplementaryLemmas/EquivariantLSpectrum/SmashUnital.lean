import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Cotensor
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Shift

/-!
# Preliminaries for smash products of 𝕃-spectra
-/

open CategoryTheory CoordinateFree OnePoint Topology
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

theorem ThomPoint.affine_second (V : Submodule ℝ U) (x : U) :
    (ThomPoint.second V).affine x = toLp 2 ![0, x] :=
  PiLp.ext fun i => by
    fin_cases i
    · exact add_zero 0
    · exact add_zero x

/-- Two families of maps from a generated `𝕃`-spectrum to an `𝕃`-spectrum that commute with the
linear isometries agree if they agree at the generators. -/
theorem IsGeneratedBy.eq_of_isom {Gen : 𝒰.indexingSet → Type} {S Z : GLSpectrum 𝒰}
    {u : ∀ V, Gen V → S.obj.space V} (hu : IsGeneratedBy S u)
    {φ φ' : ∀ V, S.obj.space V → Z.obj.space V}
    (hb : ∀ V, φ V (S.obj.base V) = φ' V (S.obj.base V))
    (hi : ∀ {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1) x,
      φ W (S.obj.isom p x) = Z.obj.isom p (φ V x))
    (hi' : ∀ {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1) x,
      φ' W (S.obj.isom p x) = Z.obj.isom p (φ' V x))
    (h : ∀ V x, φ V (u V x) = φ' V (u V x)) (V : 𝒰.indexingSet) (x) : φ V x = φ' V x := by
  refine hu (fun V x => φ V x = φ' V x) h hb (fun p x hx => ?_) (fun V W hVW x hx => ?_) V x
  · rw [hi, hi', hx]
  · refine (Z.property V W hVW).injective (Subtype.ext (ContinuousMap.ext fun a => ?_))
    change Z.obj.structureMap V W hVW (φ V x, a) = Z.obj.structureMap V W hVW (φ' V x, a)
    induction a using OnePoint.rec with
    | infty => rw [Z.obj.structureMap_infty, Z.obj.structureMap_infty]
    | coe a =>
      rw [← Z.obj.isom_translation, ← Z.obj.isom_translation, ← hi, ← hi', S.obj.isom_translation]
      exact hx _

namespace Folding

variable (e : Folding 𝒰) (V A : 𝒰.indexingSet)

/-- The isomorphism `(a, e(v, b)) ↦ e(e(a, v), b)` as a pair. -/
def assoc : ThomPoint (sumSubspace (⊥ : Submodule ℝ U) (e.sumLevel V A).1)
    (e.sumLevel (e.level V) A).1 where
  isometry := ⟨e.equiv.toLinearIsometry.comp (twistIsometry e.equiv e.isometry)⟩
  vector := 0
  map_mem x hx := by
    have h := e.mem_sumLevel.1 hx.2
    exact ⟨toLp 2 ![e.equiv (toLp 2 ![x 0, e.equiv.symm (x 1) 0]), e.equiv.symm (x 1) 1],
      ⟨⟨toLp 2 ![x 0, e.equiv.symm (x 1) 0], ⟨hx.1, h.1⟩, rfl⟩, h.2⟩, rfl⟩
  vector_mem := zero_mem _
  inner_eq_zero _ _ := inner_zero_right _

/-- The inverse of the isomorphism `(a, e(v, b)) ↦ e(e(a, v), b)` as a pair. -/
def assocInv : ThomPoint (e.sumLevel (e.level V) A).1
    (sumSubspace (⊥ : Submodule ℝ U) (e.sumLevel V A).1) where
  isometry := ⟨(twistIsometry' e.equiv e.isometry).comp e.equiv.symm.toLinearIsometry⟩
  vector := 0
  map_mem x hx := by
    have h := e.mem_sumLevel.1 hx
    have h' : e.equiv.symm (e.equiv.symm x 0) ∈ sumSubspace ⊥ V.1 :=
      (Submodule.mem_map_equiv _).1 h.1
    exact ⟨h'.1, toLp 2 ![e.equiv.symm (e.equiv.symm x 0) 1, e.equiv.symm x 1], ⟨h'.2, h.2⟩, rfl⟩
  vector_mem := zero_mem _
  inner_eq_zero _ _ := inner_zero_right _

variable {V A}

end Folding

variable {S T Z : GLSpectrum 𝒰} {Y : GLPrespectrum 𝒰}

end ComplementaryLemmas
