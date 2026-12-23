import Canon.Algebra.Homology.ProjectiveResolution
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic

open CategoryTheory Limits HomologicalComplex

namespace HT.Witnesses.Algebra.Homology.ProjectiveResolution

/-- The terms of the resolution: `ℤ` in degrees `0` and `1`, zero above. -/
def twoResX : ℕ → ModuleCat.{0} ℤ
  | 0 => ModuleCat.of ℤ ℤ
  | 1 => ModuleCat.of ℤ ℤ
  | _ + 2 => ModuleCat.of ℤ PUnit

/-- The differentials: multiplication by `2` from degree `1` to degree `0`, zero above. -/
def twoResD : ∀ n : ℕ, twoResX (n + 1) ⟶ twoResX n
  | 0 => ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  | _ + 1 => 0

/-- The chain complex `⋯ → 0 → ℤ --×2--> ℤ`. -/
def twoResComplex : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of twoResX twoResD fun n => by
    cases n <;> exact Limits.zero_comp

theorem twoResComplex_d_one_zero (x : ℤ) :
    (twoResComplex.d 1 0).hom x = 2 * x :=
  rfl

/-- Every term of the complex is a free `ℤ`-module. -/
theorem twoResComplex_free (n : ℕ) : Module.Free ℤ (twoResComplex.X n) := by
  match n with
  | 0 => exact Module.Free.self ℤ
  | 1 => exact Module.Free.self ℤ
  | n + 2 => exact Module.Free.of_subsingleton ℤ PUnit

/-- The augmentation `ℤ → ℤ/2`, reduction mod `2`. -/
def twoResAug : twoResComplex.X 0 ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

theorem twoResAug_apply (x : ℤ) : twoResAug.hom x = (x : ZMod 2) := rfl

theorem twoResAug_surjective : Function.Surjective twoResAug.hom := fun y => by
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective (n := 2) y
  exact ⟨x, hx⟩

theorem twoRes_d_comp_aug : twoResComplex.d 1 0 ≫ twoResAug = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : ℤ) => ?_)
  change ((2 * x : ℤ) : ZMod 2) = 0
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- The augmentation as a chain map to `ℤ/2` concentrated in degree `0`. -/
noncomputable def twoResπ :
    twoResComplex ⟶ (ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ (ZMod 2)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨twoResAug, twoRes_d_comp_aug⟩

theorem twoResπ_f_zero : twoResπ.f 0 = twoResAug :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The complex is exact in positive degrees: `×2` is injective, and above degree `1` all terms
vanish. -/
theorem twoResComplex_exactAt_succ (n : ℕ) : twoResComplex.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  match n with
  | 0 =>
    intro (x : ℤ) hx
    have hx' : (2 : ℤ) * x = 0 := hx
    have hx0 : (x : ℤ) = 0 := by omega
    exact ⟨0, by rw [map_zero]; exact hx0.symm⟩
  | n + 1 =>
    intro x _
    have : Subsingleton (twoResComplex.X (n + 2)) := inferInstanceAs (Subsingleton PUnit)
    exact ⟨0, Subsingleton.elim (α := twoResComplex.X (n + 2)) _ _⟩

/-- The augmentation is a quasi-isomorphism: the sequence `ℤ --×2--> ℤ --> ℤ/2 → 0` is exact. -/
instance twoResπ_quasiIso : QuasiIso twoResπ := ⟨fun n => by
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · refine ⟨?_, ?_⟩
      · rw [ShortComplex.moduleCat_exact_iff]
        intro (x : ℤ) hx
        have hx' : ((x : ℤ) : ZMod 2) = 0 := hx
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx'
        obtain ⟨y, hy⟩ := hx'
        refine ⟨y, ?_⟩
        change (twoResComplex.d 1 0).hom y = x
        rw [twoResComplex_d_one_zero]
        exact hy.symm
      · exact (ModuleCat.epi_iff_surjective _).2 fun y => twoResAug_surjective y
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · exact twoResComplex_exactAt_succ n
    · exact ChainComplex.exactAt_succ_single_obj _ _⟩

/-- Hatcher's free resolution `0 → ℤ --×2--> ℤ → ℤ/2 → 0` of the cyclic group `ℤ/2`
(Hatcher, Algebraic Topology, §3.1, p. 193): both nonzero terms are free of rank one, the
differential is multiplication by `2`, and the augmentation is reduction mod `2`. -/
noncomputable def zmod2 : ModuleCat.FreeResolution (ModuleCat.of ℤ (ZMod 2)) where
  complex := twoResComplex
  projective n := by
    have := twoResComplex_free n
    infer_instance
  π := twoResπ
  free := twoResComplex_free

end HT.Witnesses.Algebra.Homology.ProjectiveResolution
