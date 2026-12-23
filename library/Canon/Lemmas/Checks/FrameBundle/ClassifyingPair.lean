import Canon.Lemmas.Checks.FrameBundle.Discs
import Canon.Lemmas.Checks.FrameBundle.Isometry
import Canon.Lemmas.CobordismLurie.TopologicalEquivariant.CellSection
import Canon.Lemmas.Topology.EquivariantMap

/-!
# The classifying pair of a homomorphism is unique up to homotopy

`Bundle.IsClassifyingReduction` describes the classifying space of a topological group with the
vector bundle of a homomorphism to `O(n)` by its properties. Over CW complexes these determine the
pair: the total space of one universal bundle maps equivariantly to that of the other, uniquely
up to equivariant homotopy, because both are weakly contractible.

## Main statements

* `Checks.FrameBundle.exists_equivariantMap`, `Checks.FrameBundle.exists_equivariantHomotopy`: a
  principal bundle over a CW complex has an equivariant map to every weakly contractible space, and
  any two are equivariantly homotopic.
* `Checks.FrameBundle.exists_homotopyEquiv_isometry`: two classifying pairs of one homomorphism over
  CW complexes are homotopy equivalent, with isometric bundles.
-/

open Set Metric Topology unitInterval

namespace Checks.FrameBundle

section Equivariant

variable {G P X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {π : P → X} (h : IsPrincipalBundle G π)
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [Nonempty Y]
  (hY : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y))

include h hY in
/-- A principal bundle over a CW complex has an equivariant map to every weakly contractible
space with a continuous action of the group. -/
theorem exists_equivariantMap : ∃ f : C(P, Y), ∀ (g : G) p, f (g • p) = g • f p := by
  have : ContinuousSMul G P := h.continuousSMul
  obtain ⟨J, hJ, hJg⟩ := CobordismLurie.TopEq.exists_equivariant_section h
    (W := P × Y) ⟨Prod.fst, continuous_fst⟩ (fun _ _ => rfl) fun k p w hw => by
      obtain ⟨c, hc⟩ := exists_extend_disc hY (ContinuousMap.snd.comp w)
      exact ⟨p.prodMk c, fun _ => rfl, fun s => Prod.ext (hw s).symm (hc s)⟩
  exact ⟨ContinuousMap.snd.comp J, fun g p => congrArg Prod.snd (hJg g p)⟩

include h hY in
/-- Two equivariant maps of a principal bundle over a CW complex to a weakly contractible space are
joined by an equivariant homotopy. -/
theorem exists_equivariantHomotopy (f₀ f₁ : C(P, Y)) (h₀ : ∀ (g : G) p, f₀ (g • p) = g • f₀ p)
    (h₁ : ∀ (g : G) p, f₁ (g • p) = g • f₁ p) :
    ∃ H : C(P × I, Y), (∀ p, H (p, 0) = f₀ p) ∧ (∀ p, H (p, 1) = f₁ p) ∧
      ∀ (g : G) p t, H (g • p, t) = g • H (p, t) := by
  have : ContinuousSMul G P := h.continuousSMul
  let W : SubMulAction G (P × C(I, Y)) :=
    { carrier := {w | w.2 0 = f₀ w.1 ∧ w.2 1 = f₁ w.1}
      smul_mem' := by
        rintro g ⟨p, γ⟩ ⟨e₀, e₁⟩
        exact ⟨(congrArg (g • ·) e₀).trans (h₀ g p).symm,
          (congrArg (g • ·) e₁).trans (h₁ g p).symm⟩ }
  obtain ⟨J, hJ, hJg⟩ := CobordismLurie.TopEq.exists_equivariant_section h
    (W := W) ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩ (fun _ _ => rfl)
    fun k p w hw => by
      obtain ⟨c, hc₀, hc₁, hc⟩ := exists_extend_prism hY (f₀.comp p) (f₁.comp p)
        ⟨fun s => (w s).1.2, continuous_snd.comp (continuous_subtype_val.comp w.continuous)⟩
        (fun s => (w s).2.1.trans (congrArg f₀ (hw s)))
        fun s => (w s).2.2.trans (congrArg f₁ (hw s))
      exact ⟨⟨fun x => ⟨(p x, c x), hc₀ x, hc₁ x⟩,
        (p.continuous.prodMk c.continuous).subtype_mk _⟩, fun _ => rfl,
        fun s => Subtype.ext (Prod.ext (hw s).symm (hc s))⟩
  let K : C(P, C(I, Y)) :=
    ⟨fun p => (J p).1.2, continuous_snd.comp (continuous_subtype_val.comp J.continuous)⟩
  exact ⟨K.uncurry, fun p => (J p).2.1.trans (congrArg f₀ (hJ p)),
    fun p => (J p).2.2.trans (congrArg f₁ (hJ p)),
    fun g p t => congrArg (fun w : W => w.1.2 t) (hJg g p)⟩

end Equivariant

section Unique

variable {n : ℕ} {G X X' P P' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [TopologicalSpace X'] [T2Space X'] [CWComplex (univ : Set X')]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']

/-- An equivariant map between the total spaces of two universal bundles over CW complexes covers
a homotopy equivalence of the bases. -/
theorem exists_homotopyEquiv {pr : P → X} {pr' : P' → X'} (h : IsPrincipalBundle G pr)
    (h' : IsPrincipalBundle G pr') [Nonempty P] [Nonempty P']
    (hP : ∀ (k : ℕ) (p : P), Subsingleton (HomotopyGroup.Pi k P p))
    (hP' : ∀ (k : ℕ) (p : P'), Subsingleton (HomotopyGroup.Pi k P' p)) (f : C(P, P'))
    (hf : ∀ (g : G) p, f (g • p) = g • f p) :
    ∃ e : ContinuousMap.HomotopyEquiv X X', ∀ p, e (pr p) = pr' (f p) := by
  have : ContinuousSMul G P := h.continuousSMul
  have : ContinuousSMul G P' := h'.continuousSMul
  obtain ⟨f', hf'⟩ := exists_equivariantMap h' hP
  obtain ⟨γ, hγ⟩ := h.exists_continuousMap_apply_proj h' f hf
  obtain ⟨γ', hγ'⟩ := h'.exists_continuousMap_apply_proj h f' hf'
  obtain ⟨H, H₀, H₁, HG⟩ := exists_equivariantHomotopy h hP (f'.comp f) (ContinuousMap.id P)
    (fun g p => (congrArg f' (hf g p)).trans (hf' g _)) fun _ _ => rfl
  obtain ⟨K, K₀, K₁, KG⟩ := exists_equivariantHomotopy h' hP' (f.comp f') (ContinuousMap.id P')
    (fun g p => (congrArg f (hf' g p)).trans (hf g _)) fun _ _ => rfl
  obtain ⟨A, hA⟩ := h.exists_continuousMap_prod_apply_proj h H HG
  obtain ⟨B, hB⟩ := h'.exists_continuousMap_prod_apply_proj h' K KG
  refine ⟨⟨γ, γ', ⟨⟨A.comp ContinuousMap.prodSwap, fun x => ?_, fun x => ?_⟩⟩,
    ⟨⟨B.comp ContinuousMap.prodSwap, fun x => ?_, fun x => ?_⟩⟩⟩, hγ⟩
  · obtain ⟨p, rfl⟩ := h.surjective x
    exact (hA p 0).trans (by rw [H₀]; exact ((congrArg γ' (hγ p)).trans (hγ' _)).symm)
  · obtain ⟨p, rfl⟩ := h.surjective x
    exact (hA p 1).trans (congrArg pr (H₁ p))
  · obtain ⟨p, rfl⟩ := h'.surjective x
    exact (hB p 0).trans (by rw [K₀]; exact ((congrArg γ (hγ' p)).trans (hγ _)).symm)
  · obtain ⟨p, rfl⟩ := h'.surjective x
    exact (hB p 1).trans (congrArg pr' (K₁ p))

variable {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E']

/-- **The classifying pair of a homomorphism to `O(n)` is unique.** Two classifying pairs of the
same homomorphism over CW complexes are homotopy equivalent, by a homotopy equivalence of the bases
that is covered by isometries of the fibres and by an equivariant map of the universal bundles. -/
theorem exists_homotopyEquiv_isometry {χ : G →* Matrix.orthogonalGroup (Fin n) ℝ}
    {pr : P → X} {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    {pr' : P' → X'} {φ' : P' → (Bundle.orthonormalFrameBundle n E').TotalSpace}
    (h : Bundle.IsClassifyingReduction χ pr φ) (h' : Bundle.IsClassifyingReduction χ pr' φ') :
    ∃ (f : C(P, P')) (e : ContinuousMap.HomotopyEquiv X X') (T : ∀ x, E x ≃ₗᵢ[ℝ] E' (e x)),
      (∀ (g : G) p, f (g • p) = g • f p) ∧ (∀ p, e (pr p) = pr' (f p)) ∧
      Continuous fun v : Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E =>
        (⟨e v.proj, T v.proj v.2⟩ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E') := by
  have : ContinuousSMul G P' := h'.1.continuousSMul
  have : Nonempty P := h.2.1.1
  have : Nonempty P' := h'.2.1.1
  obtain ⟨f, hf⟩ := exists_equivariantMap h.1 h'.2.1.2
  obtain ⟨e, he⟩ := exists_homotopyEquiv h.1 h'.1 h.2.1.2 h'.2.1.2 f hf
  obtain ⟨T, hT, -⟩ := exists_isometry (e := e) (ψ := fun p => φ' (f p)) h.1 h.2.2.1
    (h'.2.2.1.comp f.continuous) h.2.2.2.1 (fun p => (h'.2.2.2.1 (f p)).trans (he p).symm)
    h.2.2.2.2 fun g p => (congrArg φ' (hf g p)).trans (h'.2.2.2.2 g (f p))
  exact ⟨f, e, T, hf, he, hT⟩

end Unique

end Checks.FrameBundle
