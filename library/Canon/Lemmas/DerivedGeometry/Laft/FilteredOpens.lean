import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.FunctorPrestackLaft

/-!
# Open sets of spectra along filtered colimits of algebras

An open set of the spectrum at a stage of a filtered diagram of algebras that contains the image of
the spectrum of the colimit contains that of a later stage.  The same holds for the components of a
filtered diagram of truncated animated algebras.

## Main results

* `DerivedGeometry.exists_stage_range_comap_subset`: ordinary algebras.
* `DerivedGeometry.exists_edge_range_comap_subset`: truncated animated algebras.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open DerivedGeometry.animatedAlgebras FurtherNotions.DerivedAlgebras Limits

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Algebra

variable {J : Type (u + 1)} [Category.{u + 1} J] [IsFiltered J] [EssentiallySmall.{u} J]
  {G : J ⥤ CommAlgCat.{u} k} {d : Cocone G} (hd : IsColimit d)

include hd

/-- Finitely many elements of a stage with one image in the colimit have one image at a stage. -/
theorem exists_stage_forall_eq (i : J) (a : d.pt) {N : Set (G.obj i)} (hN : N.Finite)
    (hNa : ∀ b ∈ N, (d.ι.app i).hom b = a) :
    ∃ (j : J) (f : i ⟶ j) (c : G.obj j), (d.ι.app j).hom c = a ∧ ∀ b ∈ N, (G.map f).hom b = c := by
  have := preservesFilteredColimits_forget (k := k)
  obtain ⟨j, f, c, hc, h⟩ := LanglandsSpectral.exists_stage_forall_map_eq
    (liftValues (forget (CommAlgCat.{u} k))) hd
    (fun J _ _ => exists_stage_of_preservesFilteredColimits (forget (CommAlgCat.{u} k)) J)
    (ULift.up a) i (N := ULift.down ⁻¹' N) (hN.preimage ULift.down_injective.injOn)
    fun b hb => ULift.ext _ _ (hNa b.down hb)
  exact ⟨j, f, c.down, congrArg ULift.down hc, fun b hb => congrArg ULift.down (h ⟨b⟩ hb)⟩

/-- An ideal at a stage that generates the unit ideal in the colimit does so at a later stage. -/
theorem exists_stage_map_eq_top {i : J} (I : Ideal (G.obj i))
    (hI : I.map (d.ι.app i).hom.toRingHom = ⊤) :
    ∃ (j : J) (f : i ⟶ j), I.map (G.map f).hom.toRingHom = ⊤ := by
  let φ : ∀ {b c : J} (_ : b ⟶ c), G.obj b →+* G.obj c := fun f => (G.map f).hom.toRingHom
  let ψ : ∀ b : J, G.obj b →+* (d.pt : Type u) := fun b => (d.ι.app b).hom.toRingHom
  have hψ : ∀ {b c : J} (f : b ⟶ c) z, ψ c (φ f z) = ψ b z := fun f z =>
    congrArg (fun g => g.hom z) (d.w f)
  have hφ : ∀ {b c e : J} (f : b ⟶ c) (g : c ⟶ e) z, φ g (φ f z) = φ (f ≫ g) z := fun f g z =>
    congrArg (fun l => l.hom z) (G.map_comp f g).symm
  have hmem : ∀ {b c : J} (f : i ⟶ b) (g : b ⟶ c) {y}, y ∈ I.map (φ f) →
      φ g y ∈ I.map (φ (f ≫ g)) := fun f g y hy => by
    have := Ideal.mem_map_of_mem (φ g) hy
    rwa [Ideal.map_map, show (φ g).comp (φ f) = φ (f ≫ g) from RingHom.ext (hφ f g)] at this
  have key : ∀ z ∈ I.map (ψ i), ∃ (b : J) (f : i ⟶ b) (y : _), y ∈ I.map (φ f) ∧ ψ b y = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨i, 𝟙 i, φ (𝟙 i) y, Ideal.mem_map_of_mem _ hy, hψ _ _⟩
    | zero => exact ⟨i, 𝟙 i, 0, zero_mem _, map_zero _⟩
    | add z z' _ _ ih ih' =>
      obtain ⟨b, f, y, hy, rfl⟩ := ih
      obtain ⟨b', f', y', hy', rfl⟩ := ih'
      obtain ⟨c, g, g', hc⟩ := IsFiltered.span f f'
      refine ⟨c, f ≫ g, φ g y + φ g' y', add_mem (hmem f g hy) (hc ▸ hmem f' g' hy'), ?_⟩
      rw [map_add, hψ, hψ]
    | smul r z _ ih =>
      obtain ⟨b, f, y, hy, rfl⟩ := ih
      obtain ⟨c, g, s, hs, -⟩ := exists_stage_forall_eq hd b r Set.finite_empty fun _ h => h.elim
      refine ⟨c, f ≫ g, s * φ g y, Ideal.mul_mem_left _ _ (hmem _ _ hy), ?_⟩
      rw [map_mul, hψ]
      exact congrArg (fun t : d.pt => t * ψ b y) hs
  obtain ⟨b, f, y, hy, hy1⟩ := key 1 ((Ideal.eq_top_iff_one _).1 hI)
  obtain ⟨c, g, e, -, he⟩ := exists_stage_forall_eq hd b 1 (Set.toFinite {y, 1}) (by
    rintro _ (rfl | rfl)
    · exact hy1
    · exact map_one _)
  refine ⟨c, f ≫ g, (Ideal.eq_top_iff_one _).2 ?_⟩
  have h : φ g y = 1 := (he y (by simp)).trans ((he 1 (by simp)).symm.trans (map_one _))
  exact h ▸ hmem f g hy

/-- **An open set at a stage that contains the image of the spectrum of the colimit** contains that
of a later stage. -/
theorem exists_stage_range_comap_subset {i : J}
    (U : TopologicalSpace.Opens (PrimeSpectrum (G.obj i)))
    (hU : Set.range (PrimeSpectrum.comap (d.ι.app i).hom.toRingHom) ⊆ (U : Set _)) :
    ∃ (j : J) (f : i ⟶ j),
      Set.range (PrimeSpectrum.comap (G.map f).hom.toRingHom) ⊆ (U : Set _) := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 U.isOpen.isClosed_compl
  have key : ∀ {R : Type u} [CommRing R] (φ : G.obj i →+* R),
      Set.range (PrimeSpectrum.comap φ) ⊆ (U : Set _) ↔ I.map φ = ⊤ := fun φ => by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, Ideal.map, PrimeSpectrum.zeroLocus_span,
      ← PrimeSpectrum.preimage_comap_zeroLocus, ← hI, Set.range_subset_iff,
      Set.eq_empty_iff_forall_notMem]
    exact forall_congr' fun _ => not_not.symm
  obtain ⟨j, f, h⟩ := exists_stage_map_eq_top hd I ((key _).1 hU)
  exact ⟨j, f, (key _).2 h⟩

end Algebra

section Nerve

variable {K S : SSet.{u + 1}} [SSet.Quasicategory K] [∀ n, Small.{u} (K.obj n)]
  (hK : SSet.IsCardinalFiltered.{u} Cardinal.aleph0 K) (r : S ⟶ nerve (CommAlgCat.{u} k))
  {g : K ⊗ Δ[1] ⟶ S} {x : S _⦋0⦌} (hx : ι₁ ≫ g = SSet.const x)
  (hg : InfinityCat.IsColimitCocone (g ≫ r) (r.app _ x))

include hK hg

/-- **Open sets along a filtered colimit in a nerve**, of algebras that depend on more. -/
theorem exists_edge_range_comap_subset {v : K _⦋0⦌}
    (U : TopologicalSpace.Opens (PrimeSpectrum
      (baseObject r ((ι₀ ≫ g).app _ v) : CommAlgCat.{u} k)))
    (hU : Set.range (PrimeSpectrum.comap (baseHom r (cylinderLeg g hx v)).hom.toRingHom) ⊆
      (U : Set _)) :
    ∃ (w : K _⦋0⦌) (e : SSet.Edge v w), Set.range (PrimeSpectrum.comap
      (baseHom r (e.map (ι₀ ≫ g))).hom.toRingHom) ⊆ (U : Set _) := by
  have := LanglandsSpectral.isFiltered_homotopyCategory le_rfl hK
  have := LanglandsSpectral.essentiallySmall_homotopyCategory (K := K)
  have hleg : ∀ v, (cylinderLeg g hx v).edge =
      g.app _ (K.σ 0 v, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :=
    fun v => congrArg (g.app _) (Prod.ext
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => K.map θ.op v) (Subsingleton.elim _ _)) rfl)
  obtain ⟨⟨a₀, ι⟩, rfl, ⟨hd⟩, hdα⟩ := LanglandsSpectral.nonempty_isColimit_indexFunctor
    (ι₀ ≫ g ≫ r) (h := g ≫ r) (a := baseObject r x)
    (α := fun v => baseHom r (cylinderLeg g hx v)) rfl
    ((Equiv.symm_apply_apply nerveEquiv (r.app _ x)).symm ▸ hg)
    (fun v => (congrArg (r.app _) (hleg v)).symm.trans
      (mk₁_homEquiv_map.{u, u + 1} r (cylinderLeg g hx v)).symm)
  have hα : ι.app (Truncated.HomotopyCategory.mk v) = baseHom r (cylinderLeg g hx v) :=
    eq_of_heq (hdα v)
  obtain ⟨j, f, hf⟩ := exists_stage_range_comap_subset hd
    (i := Truncated.HomotopyCategory.mk v) U (hα ▸ hU)
  obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective j
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  have he : (indexFunctor (ι₀ ≫ g ≫ r)).map (Truncated.HomotopyCategory.homMk e.toTruncated) =
      baseHom r (e.map (ι₀ ≫ g)) := indexFunctor_map _ e
  exact ⟨w, e, (congrArg (fun φ : baseObject r ((ι₀ ≫ g).app _ v) ⟶
    baseObject r ((ι₀ ≫ g).app _ w) =>
      Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ⊆ (U : Set _)) he).mp hf⟩

end Nerve

end DerivedGeometry
