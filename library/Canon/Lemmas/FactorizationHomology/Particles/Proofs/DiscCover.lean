import Canon.Lemmas.FactorizationHomology.Particles.Kind
import Canon.Lemmas.FactorizationHomology.Particles.Proofs.ConfigurationParts
import Canon.Lemmas.FactorizationHomology.Particles.Proofs.SurfaceDisks

/-!
# Configurations of particles in open disks

The configurations of particles with bodies in one of the open disks of a surface model all
configurations: particles shrink into neighbourhoods of their centres, and finitely many centres lie
in an open disk.

## Main definition

* `FactorizationHomology.ParticleKind.configIn M V`: the configurations of particles with bodies in
  `V`.

## Main result

* `FactorizationHomology.ParticleKind.isWeakEquivalence_discs`
-/

open CategoryTheory MonoidalCategory Set Simplicial TopologicalSpace
open CartesianMonoidalCategory (snd)

noncomputable section

namespace FactorizationHomology.ParticleKind

variable {s : Bool} (K : ParticleKind s) (M : Surface.{0} s)

/-- The configurations of particles with bodies in a subset of the surface. -/
def configIn (V : Set M) : (K.config M).Subcomplex :=
  TopCat.configurationsIn _ {x | K.body x ⊆ V}

/-- The configurations of particles with centres in a subset of the surface. -/
def centredIn (V : Set M) : (K.config M).Subcomplex :=
  TopCat.configurationsIn _ (K.centre M ⁻¹' V)

variable {M}

theorem configIn_mono {V W : Set M} (h : V ⊆ W) : K.configIn M V ≤ K.configIn M W :=
  TopCat.configurationsIn_mono fun _ hx => Subset.trans hx h

theorem configIn_le_centredIn (V : Set M) : K.configIn M V ≤ K.centredIn M V :=
  TopCat.configurationsIn_mono fun x hx => hx (K.centre_mem x)

/-- The configurations with bodies in an open subset model those with centres in it. -/
theorem isWeakEquivalence_configIn {V : Set M} (hV : IsOpen V) :
    Canon.IsWeakEquivalence (Subfunctor.homOfLe (K.configIn_le_centredIn V)) := by
  refine TopCat.isWeakEquivalence_configurationsIn_of_deformations (A := {x | K.body x ⊆ V})
    (B := K.centre M ⁻¹' V) (fun x h => disjoint_left.1 h (K.centre_mem x) (K.centre_mem x))
      (fun x hx => hx (K.centre_mem x)) fun C hC hCV => ?_
  obtain ⟨φ, h0, h1, h2, h3⟩ := K.exists_shrinking hC hV hCV
  exact ⟨φ, h0, fun t x hx => (h2 t x).trans hx, fun t x hx => by rwa [mem_preimage, h1],
    fun t x y h => h.mono (h2 t x) (h2 t y), h3⟩

variable (M)

/-- **Configurations in open disks.** The configurations with bodies in one of the open disks, the
disjoint unions of planes in the surface, model all configurations. -/
theorem isWeakEquivalence_discs : Canon.IsWeakEquivalence
    ((SSet.mappingSimplex fun t : (nerve {V : Opens M // Surface.IsDiscOpen M V}) _⦋0⦌ =>
      K.configIn M ((t.obj 0).1 : Set M)).ι ≫ snd (nerve _) (K.config M)) := by
  have hA : IsModelledByCovers fun V : Opens M => K.centredIn M (V : Set M) :=
    TopCat.isModelledByCovers_configurationsIn (K.centre M)
  refine (SSet.mappingSimplex.isWeakEquivalence_snd_iff_of_map (g := 𝟙 _)
    (F := fun t : (nerve {V : Opens M // Surface.IsDiscOpen M V}) _⦋0⦌ =>
      K.centredIn M ((t.obj 0).1 : Set M)) (fun t => K.configIn_le_centredIn _)
    (fun e => K.configIn_mono (leOfHom (e.map' 0 1))) (fun e => hA.monotone (leOfHom (e.map' 0 1)))
    (.of_isIso _) fun t => K.isWeakEquivalence_configIn (t.obj 0).1.2).2 ?_
  obtain ⟨h1, h2⟩ := hA.models_isDiscOpen
  have : IsIso (K.centredIn M (M.planePoints : Set M)).ι := ⟨SSet.Subcomplex.lift (𝟙 _)
    fun _ _ _ _ _ _ => Surface.mem_planePoints_iff.2 (K.exists_plane _), rfl, rfl⟩
  exact (h2.comp (.of_isIso (K.centredIn M (M.planePoints : Set M)).ι) :)

end FactorizationHomology.ParticleKind
