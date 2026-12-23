/-
The line bundles of a cap and a cup on their composite.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.LocusPoints
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepShift
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CompositeLocus
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.HomogeneousBases
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusComponents
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositePairing

/-!
# The line bundles of a cap and a cup on their composite

The bundle of a cap and the dual bundle of a cup, pulled back to the triples that both relate, pair
by a natural map of coordinates carrying the one step to the other.  Then their product is, up to
the weight of the pairing, the structure sheaf of that locus, pulled back from the diagonal.

## Main definitions and results

* `CautisKamnitzer.capData`, `CautisKamnitzer.cupData`, `CautisKamnitzer.diagonalUnitData`
* `CautisKamnitzer.nonempty_twist_capCup_iso`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram Matrix

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

section Bases

variable {N n : ℕ} (hN : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- A step of a line bundle is trivialised by a basis. -/
theorem isTrivialisedBy_lineData {U : ChartSet n} {k : Fin n}
    {c e : Fin 2 × Fin N → chartOverlap hN U} {η : ℤ} (h : IsStepBasis (chartChain hN U) k c e)
    (he : IsHomogeneous (X := chartDiagram hN d w) (torusWeight d w) η e)
    (hc : IsHomogeneous (X := chartDiagram hN d w) (fun p => -torusWeight d w p) (-η) c) :
    (lineData hN d w k).IsTrivialisedBy U e c η :=
  ⟨h.1, he, hc, h.2.1, h.2.2.1, h.2.2.2⟩

/-- A step of a dual line bundle is trivialised by a basis. -/
theorem isTrivialisedBy_dualLineData {U : ChartSet n} {k : Fin n}
    {c e : Fin 2 × Fin N → chartOverlap hN U} {η : ℤ} (h : IsStepBasis (chartChain hN U) k c e)
    (he : IsHomogeneous (X := chartDiagram hN d w) (torusWeight d w) η e)
    (hc : IsHomogeneous (X := chartDiagram hN d w) (fun p => -torusWeight d w p) (-η) c) :
    (dualLineData hN d w k).IsTrivialisedBy U c e (-η) where
  mem_num := fun v hv => h.2.2.1 v hv
  isHomogeneous := hc
  isHomogeneous_form := fun p => by
    simpa [dualLineData, Subquotient.exp] using he p
  dot_eq_one := (dotProduct_comm e c).trans h.2.1
  dot_den := fun v hv => (dotProduct_comm e v).trans (hv e h.1)
  sub_mem :=
    have key : ∀ v ∈ annihilatorVectors ((chartChain hN U).member k),
        v - (e ⬝ᵥ v) • c ∈ annihilatorVectors ((chartChain hN U).member ((k : ℕ) + 1)) :=
      fun v hv x hx => by
        have h0 : v ⬝ᵥ (x - (c ⬝ᵥ x) • e) = 0 := hv _ (h.2.2.2 x hx)
        rw [dotProduct_sub, dotProduct_smul, dotProduct_comm v e, smul_eq_mul, sub_eq_zero] at h0
        show (v - (e ⬝ᵥ v) • c) ⬝ᵥ x = 0
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, h0, sub_eq_zero]
        exact mul_comm _ _
    key

end Bases

variable {N n : ℕ} (hn : n ≤ N) (hN : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (p q : Fin (n + 1))

/-- The data of the sheaf of a cap. -/
abbrev capData :
    ((chartDiagram hn d w).prod (chartDiagram hN d w)).Subquotient (Fin 2 × Fin N) :=
  restrictToLocus d w hn hN (fun _ _ M L => InCapCorrespondence p M L)
    ((lineData hN d w p.castSucc).pullbackSpan (GradedRingDiagram.Map.snd _ _))

/-- The data of the sheaf of a cup. -/
abbrev cupData :
    ((chartDiagram hN d w).prod (chartDiagram hn d w)).Subquotient (Fin 2 × Fin N) :=
  restrictToLocus d w hN hn (fun _ _ L M => InCapCorrespondence q M L)
    ((dualLineData hN d w q.succ).pullbackSpan (GradedRingDiagram.Map.fst _ _))

/-- The data of the structure sheaf of the diagonal. -/
abbrev diagonalUnitData : ((chartDiagram hn d w).prod (chartDiagram hn d w)).Subquotient PUnit :=
  restrictToLocus d w hn hn (fun _ _ M M' => M = M') (Subquotient.unit _)

/-- The ideal of the triples related by the cap and by the cup. -/
abbrev zigzagIdeal (U : ChartSet (n + 2) × ChartSet n × ChartSet n) :=
  compositeLocusIdeal hn hN hn d w (fun _ _ M L => InCapCorrespondence p M L)
    (fun _ _ L M => InCapCorrespondence q M L) U

/-- The relations of caps are closed. -/
theorem isClosedRelation_cap (hN : n + 2 ≤ N) :
    IsClosedRelation (N := N) (n := n) (m := n + 2) (fun _ _ M L => InCapCorrespondence p M L) :=
  fun _ _ _ _ _ _ hs ht => exists_ideal_capRel p.1 hN hs ht

/-- The relations of cups are closed. -/
theorem isClosedRelation_cup (hN : n + 2 ≤ N) :
    IsClosedRelation (N := N) (n := n + 2) (m := n) (fun _ _ L M => InCapCorrespondence q M L) :=
  fun _ _ _ _ _ _ ht hs => exists_ideal_capRel q.1 hN hs ht

/-- The ideal of a cap has homogeneous components. -/
theorem hasComponents_capIdeal (U : ChartSet n × ChartSet (n + 2)) :
    HasComponents (X := (chartDiagram hn d w).prod (chartDiagram hN d w))
      (locusIdeal hn hN (fun _ _ M L => InCapCorrespondence p M L) U) :=
  fun _ hx => component_mem_locusIdeal d w (Rel := fun _ _ M L => InCapCorrespondence p M L)
    (fun _ _ _ _ f _ _ h => CapRel.map h hN f) (fun _ _ _ _ hu _ _ h => CapRel.scale hu h) hx

/-- The ideal of a cup has homogeneous components. -/
theorem hasComponents_cupIdeal (U : ChartSet (n + 2) × ChartSet n) :
    HasComponents (X := (chartDiagram hN d w).prod (chartDiagram hn d w))
      (locusIdeal hN hn (fun _ _ L M => InCapCorrespondence q M L) U) :=
  fun _ hx => component_mem_locusIdeal d w (Rel := fun _ _ L M => InCapCorrespondence q M L)
    (fun _ _ _ _ f _ _ h => CapRel.map h hN f) (fun _ _ _ _ hu _ _ h => CapRel.scale hu h) hx

/-- The ideal of the diagonal has homogeneous components. -/
theorem hasComponents_diagonalIdeal (U : ChartSet n × ChartSet n) :
    HasComponents (X := (chartDiagram hn d w).prod (chartDiagram hn d w))
      (locusIdeal hn hn (fun _ _ M M' => M = M') U) :=
  fun _ hx => component_mem_locusIdeal d w (Rel := fun _ _ M M' => M = M')
    (fun _ _ _ _ f _ _ h => congrArg (Chain.map f) h)
    (fun _ _ _ _ hu _ _ h => congrArg (fun M => M.scale hu) h) hx

/-- Restriction keeps the ideal of the composite. -/
theorem res_mem_zigzagIdeal {U V : ChartSet (n + 2) × ChartSet n × ChartSet n} (h : U ≤ V) :
    ∀ x ∈ zigzagIdeal hn hN d w p q U,
      ((chartDiagram hN d w).prod ((chartDiagram hn d w).prod (chartDiagram hn d w))).res h x ∈
        zigzagIdeal hn hN d w p q V :=
  res_mem_compositeIdeal (X := chartDiagram hn d w) (Y := chartDiagram hN d w)
    (Z := chartDiagram hn d w) (fun h x hx => res_mem_locusIdeal hn hN _ h x hx)
    (fun h x hx => res_mem_locusIdeal hN hn _ h x hx) h

variable (Z : GradedRingDiagram (ChartSet (n + 2) × ChartSet n × ChartSet n))

/-- **The product of the bundles of a cap and a cup on their composite** is a twist of the
structure sheaf pulled back from the diagonal, for a natural pairing of the two steps, when the
composite lies over the diagonal. -/
theorem nonempty_twist_capCup_iso (m : ℤ)
    (hZ : Z = (chartDiagram hN d w).prod ((chartDiagram hn d w).prod (chartDiagram hn d w)))
    (f : ∀ (A : Type) [CommRing A], (Fin 2 × Fin N → A) →ₗ[A] (Fin 2 × Fin N → A))
    (hf : ∀ (A B : Type) [CommRing A] [CommRing B] (g : A →+* B) (v : Fin 2 × Fin N → A),
      g ∘ f A v = f B (g ∘ v))
    (hweight : ∀ U (v : Fin 2 × Fin N → Z.ring U) (k : ℤ),
      (∀ x, v x ∈ Z.piece U (k - torusWeight d w x)) →
      ∀ x, f _ v x ∈ Z.piece U (k + m + -torusWeight d w x))
    (hmem : ∀ (C : Type) [CommRing C] (M M' : Chain C N n) (L : Chain C N (n + 2)),
      CapRel p M L → CapRel q M' L → ∀ r ≤ 1, ∀ x ∈ L.member ((p : ℕ) + r),
        f C x ∈ L.member ((q : ℕ) + 1 + r))
    (hLK : ∀ U, ∀ r ∈ locusIdeal hn hn (fun _ _ M M' => M = M')
        ((Map.snd (chartDiagram hN d w) ((chartDiagram hn d w).prod (chartDiagram hn d w))).base U),
      (Map.snd (chartDiagram hN d w) ((chartDiagram hn d w).prod (chartDiagram hn d w))).app U r ∈
        zigzagIdeal hn hN d w p q U)
    (hunit : ∀ (C : Type) [CommRing C] (M M' : Chain C N n) (L : Chain C N (n + 2)),
      CapRel p M L → CapRel q M' L → ∀ c e c' e', IsStepBasis L p c e →
        IsStepBasis L ((q : ℕ) + 1) c' e' → IsUnit (c' ⬝ᵥ f C e)) :
    Nonempty ((((chartDiagram hN d w).prod
        ((chartDiagram hn d w).prod (chartDiagram hn d w))).twist m).obj
      (((capData hn hN d w p).pullbackSpan (Map.proj₁₂ (chartDiagram hn d w) (chartDiagram hN d w)
          (chartDiagram hn d w))).tensorSpan
        ((cupData hn hN d w q).pullbackSpan (Map.proj₂₃ (chartDiagram hn d w) (chartDiagram hN d w)
          (chartDiagram hn d w)))).toModule ≅
      (((diagonalUnitData hn d w).pullbackSpan (Map.snd _ _)).restrictTo
        (zigzagIdeal hn hN d w p q) fun h x hx =>
          res_mem_zigzagIdeal hn hN d w p q h x hx).toModule) := by
  subst hZ
  refine Subquotient.nonempty_twist_pairing_iso (X := chartDiagram hn d w)
    (Z := chartDiagram hn d w) (lineData hN d w p.castSucc)
    (dualLineData hN d w q.succ) (fun h x hx => res_mem_locusIdeal hn hN _ h x hx)
    (fun h x hx => res_mem_locusIdeal hN hn _ h x hx)
    (fun h x hx => res_mem_locusIdeal hn hn _ h x hx) m f hf hweight
    (hasComponents_capIdeal hn hN d w p) (hasComponents_cupIdeal hn hN d w q)
    (hasComponents_diagonalIdeal hn d w) hLK fun U => ?_
  let Y := (chartDiagram hN d w).prod ((chartDiagram hn d w).prod (chartDiagram hn d w))
  let K : Ideal (Y.ring U) := zigzagIdeal hn hN d w p q U
  obtain ⟨M, M', h₁, h₂⟩ := exists_rel_compositeLocusIdeal hn hN hn d w
    (isClosedRelation_cap p hN) (isClosedRelation_cup q hN) U
    (IsScalarTower.toAlgHom ℂ (Y.ring U) (Y.ring U ⧸ K))
    fun x hx => (Ideal.Quotient.eq_zero_iff_mem (I := K)).2 hx
  obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show (p : ℕ) < n + 2 by omega)
  obtain ⟨c', e', η', hb', he', hc'⟩ := exists_isStepBasis_homogeneous hN d w U.1
    (show (q : ℕ) + 1 < n + 2 by omega)
  refine ⟨fun a b h => ?_, e, c, η, c', e', -η',
    isTrivialisedBy_lineData hN d w (k := p.castSucc) hb he hc,
    isTrivialisedBy_dualLineData hN d w (k := q.succ) hb' he' hc', ?_⟩
  · rw [dotProduct_comm]
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact comp_mem_annihilatorVectors _ hb _ ((member_map _ _ _).le
        (hmem _ M M' _ h₁ h₂ 0 zero_le_one _
          ((member_map _ _ _).ge (Submodule.comp_mem_coordMap ha))))
    · exact comp_mem_annihilatorVectors _ hb _ ((member_map _ _ _).le
        (hmem _ M M' _ h₁ h₂ 1 le_rfl _
          ((member_map _ _ _).ge (Submodule.comp_mem_coordMap ha))))
  · rw [dotProduct_comm]
    exact hunit _ M M' _ h₁ h₂ _ _ _ _ (hb.map _) (hb'.map _)

end CautisKamnitzer

end
