import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Basic

/-!
# The formal completion along the graphs as a formal spectrum

For a proper `X` and an affine test scheme the formal completion of `X ×_B S` along the graphs, the
union of their infinitesimal neighbourhoods, is the formal spectrum of the topological algebra
`discAlgebra`: its points with values in a ring `T` are the continuous maps of this algebra to the
discrete ring `T`.

## Main results

* `ClassicalLanglands.continuous_discAlgebra_iff`: a map to a discrete ring is continuous exactly
  when it comes from a map to a neighbourhood.
* `ClassicalLanglands.IsDiscInclusion.bijOn_continuous`: the points of the formal completion.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace ClassicalLanglands

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] {x : ι → (S ⟶ X)} {T : Type u}
  [TopologicalSpace T]

/-- What depends only on the restriction to a neighbourhood is continuous. -/
theorem continuous_comp_discRestrict (n : ℕ) (h : Γ((graphsNeighbourhood x).obj n, ⊤) → T) :
    Continuous fun r : (discAlgebra x).right ↦ h (discRestrict x n r) := by
  let F := (graphsNeighbourhood x).op ⋙ Scheme.Γ
  let _ (n : ℕᵒᵖ) : TopologicalSpace (F.obj n) := ⊥
  have (n : ℕᵒᵖ) : DiscreteTopology (F.obj n) := ⟨rfl⟩
  let f : discRing x →+* ∀ n, F.obj n := RingHom.pi fun n ↦ (limit.π F n).hom
  let h' : F.obj (op n) → T := h
  have hf : Continuous (show (discAlgebra x).right → ∀ n, F.obj n from f) := continuous_induced_dom
  exact (continuous_of_discreteTopology (f := h')).comp ((continuous_apply (op n)).comp hf)

variable [CommRing T] [DiscreteTopology T] {φ : (discAlgebra x).right →+* T}

/-- A continuous map of the functions on the formal completion to a discrete ring kills the
functions that vanish on some neighbourhood of the graphs. -/
theorem exists_discKer_le_ker (h : Continuous φ) : ∃ n, discKer x n ≤ RingHom.ker φ := by
  let F := (graphsNeighbourhood x).op ⋙ Scheme.Γ
  let _ (n : ℕᵒᵖ) : TopologicalSpace (F.obj n) := ⊥
  have (n : ℕᵒᵖ) : DiscreteTopology (F.obj n) := ⟨rfl⟩
  let f : discRing x →+* ∀ n, F.obj n := RingHom.pi fun n ↦ (limit.π F n).hom
  obtain ⟨U, hU, hUφ⟩ := isOpen_induced_iff.1 ((isOpen_discrete {(0 : T)}).preimage h)
  have hmem : ∀ r, f r ∈ U ↔ φ r = 0 := fun r ↦ Set.ext_iff.1 hUφ r
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hU (f 0) ((hmem 0).2 (map_zero φ))
  refine ⟨I.sup unop, fun r hr ↦ (hmem r).1 (hI fun n hn ↦ ?_)⟩
  have h0 : f r n = f 0 n :=
    ((mem_discKer x).1 (antitone_discKer x (Finset.le_sup (f := unop) hn) hr)).trans
      (map_zero (limit.π F n).hom).symm
  exact h0 ▸ (hu n hn).2

variable [IsProper X.hom] [IsAffine S.left]

omit [TopologicalSpace T] [DiscreteTopology T] in
/-- A map of the functions on the disc that kills those that vanish on a neighbourhood comes from
this neighbourhood. -/
theorem exists_comp_neighbourhoodToDisc_eq {n : ℕ} (h : discKer x n ≤ RingHom.ker φ) :
    ∃ g : Spec (.of T) ⟶ (graphsNeighbourhood x).obj n,
      g ≫ neighbourhoodToDisc x n = Spec.map (CommRingCat.ofHom φ) := by
  let π := limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n)
  let ψ : Γ((graphsNeighbourhood x).obj n, ⊤) →+* T :=
    RingHom.liftOfSurjective (discRestrict x n) (surjective_discRestrict x n) ⟨φ, h⟩
  have hψ : π ≫ CommRingCat.ofHom ψ = CommRingCat.ofHom φ :=
    CommRingCat.hom_ext (RingHom.liftOfSurjective_comp _ _ _)
  exact ⟨Spec.map (CommRingCat.ofHom ψ) ≫ inv ((graphsNeighbourhood x).obj n).toSpecΓ,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id_assoc _ _)).trans
      ((Spec.map_comp π (CommRingCat.ofHom ψ)).symm.trans (congrArg Spec.map hψ)))⟩

/-- **The formal completion is ind-affine.** A map of the functions on the formal completion to a
discrete ring is continuous exactly when it comes from a map of the spectrum to an infinitesimal
neighbourhood of the graphs. -/
theorem continuous_discAlgebra_iff :
    Continuous φ ↔ ∃ n, ∃ g : Spec (.of T) ⟶ (graphsNeighbourhood x).obj n,
      g ≫ neighbourhoodToDisc x n = Spec.map (CommRingCat.ofHom φ) := by
  refine ⟨fun h ↦ (exists_discKer_le_ker h).imp fun n ↦ exists_comp_neighbourhoodToDisc_eq, ?_⟩
  rintro ⟨n, g, hg⟩
  let π := limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n)
  let ψ := Spec.preimage (g ≫ ((graphsNeighbourhood x).obj n).toSpecΓ)
  have hψ : π ≫ ψ = CommRingCat.ofHom φ := Spec.map_injective <|
    (Spec.map_comp π ψ).trans ((congrArg (· ≫ Spec.map π) (Spec.map_preimage _)).trans
      ((Category.assoc _ _ _).trans hg))
  exact (continuous_comp_discRestrict n ψ.hom).congr fun r ↦
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hψ) r

/-- **The formal completion is the formal spectrum of its topological algebra.** The inclusion of
the disc makes the continuous maps of the algebra to a discrete ring `T` correspond to the maps of
`Spec T` to `X ×_B S` that factor through an infinitesimal neighbourhood of the graphs. -/
theorem IsDiscInclusion.bijOn_continuous {i : affineDisc x ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) :
    Set.BijOn
      (fun φ : (discAlgebra x).right →+* T ↦
        (Spec.map (CommRingCat.ofHom φ) : Spec (.of T) ⟶ affineDisc x) ≫ i)
      {φ | Continuous φ} {f | ∃ n, ∃ g, g ≫ (graphsIdeal x ^ (n + 1)).subschemeι = f} := by
  have hgi {n} {φ : (discAlgebra x).right →+* T} {g : Spec (.of T) ⟶ (graphsNeighbourhood x).obj n}
      (hg : g ≫ neighbourhoodToDisc x n = Spec.map (CommRingCat.ofHom φ)) :
      g ≫ (graphsIdeal x ^ (n + 1)).subschemeι =
        (Spec.map (CommRingCat.ofHom φ) : Spec (.of T) ⟶ affineDisc x) ≫ i :=
    (congrArg (g ≫ ·) (hi n)).symm.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ i) hg))
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ ψ hψ h ↦ ?_, ?_⟩
  · obtain ⟨n, g, hg⟩ := continuous_discAlgebra_iff.1 hφ
    exact ⟨n, g, hgi hg⟩
  · obtain ⟨m, hm⟩ := exists_discKer_le_ker hφ
    obtain ⟨n, hn⟩ := exists_discKer_le_ker hψ
    obtain ⟨f, hf⟩ := exists_comp_neighbourhoodToDisc_eq
      ((antitone_discKer x (le_max_left m n)).trans hm)
    obtain ⟨g, hg⟩ := exists_comp_neighbourhoodToDisc_eq
      ((antitone_discKer x (le_max_right m n)).trans hn)
    have hfg : f = g := (cancel_mono (graphsIdeal x ^ (max m n + 1)).subschemeι).1
      ((hgi hf).trans (h.trans (hgi hg).symm))
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective (hf.symm.trans (hfg ▸ hg)))
  · rintro _ ⟨n, g, rfl⟩
    have hg := (Spec.map_preimage (g ≫ neighbourhoodToDisc x n)).symm
    exact ⟨(Spec.preimage (g ≫ neighbourhoodToDisc x n)).hom,
      continuous_discAlgebra_iff.2 ⟨n, g, hg⟩, (hgi hg).symm⟩

end ClassicalLanglands
