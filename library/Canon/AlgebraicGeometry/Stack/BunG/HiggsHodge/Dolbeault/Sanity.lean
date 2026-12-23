import Canon.AlgebraicGeometry.Stack.BunG.HiggsHodge.Dolbeault
import Canon.Lemmas.ComplementaryLemmas.DolbeaultPoint.Space
import Canon.Lemmas.ComplementaryLemmas.HiggsInverseImage

/-!
# Tests for `DolbeaultModuliSpace`
-/

noncomputable section

namespace ComplementaryLemmas.DolbeaultTests

open CategoryTheory Limits AlgebraicGeometry Scheme

universe u

section Isomorphic

variable {X : Scheme.{u}} {H : X.HilbertPolynomialData}

/-- Isomorphism of Higgs sheaves sees the Higgs field: a Higgs sheaf with `θ = 0` is not
isomorphic to one with `θ ≠ 0`.
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
theorem not_isomorphic_of_field_eq_zero (E F : X.HiggsSheaf H) (h0 : E.field = 0)
    (h1 : F.field ≠ 0) : ¬ E.Isomorphic F := by
  rintro ⟨e, he⟩
  rw [h0, zero_comp] at he
  apply h1
  have := congrArg (e.inv ≫ ·) he
  simpa using this.symm

/-- **Inverse images** of families of Higgs bundles along the identity and along composites.
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
theorem isPullback_id_and_comp {n : ℕ} {T T' T'' : Over (Spec (.of H.baseField))}
    (E : HiggsFamily H n T) (E' : HiggsFamily H n T') (E'' : HiggsFamily H n T'') (h : T' ⟶ T)
    (h' : T'' ⟶ T') :
    E.IsPullback (𝟙 T) E ∧
      (E'.IsPullback h E → E''.IsPullback h' E' → E''.IsPullback (h' ≫ h) E) :=
  ⟨HiggsInverseImage.isPullback_id E, HiggsInverseImage.isPullback_comp⟩

end Isomorphic

variable {X : Scheme.{0}} {H : X.HilbertPolynomialData} [Algebra H.baseField ℂ] {n : ℕ}

/-- A semistable vector bundle `E` with vanishing rational Chern classes, with the zero Higgs field,
is parametrised by `M_Dol`.
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
theorem exists_dolbeaultObject_zero_field (E : X.Modules)
    (hcoh : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) E)
    (hlf : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) E) (hpure : E.IsPure)
    (hrk : 0 < H.genericRank E)
    (hss : ∀ F : Subobject E, SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf)
      (F : X.Modules) → 0 < H.genericRank F → H.bundleSlope F ≤ H.bundleSlope E)
    (c : RationalChernCharacter H.structureMorphism E) (hc : ∀ i, 0 < i → c.ch i = 0) :
    ∃ F : X.DolbeaultObject H c.rank, F.1.sheaf = E ∧ F.1.field = 0 := by
  refine ⟨⟨{ sheaf := E, field := 0, coherent := hcoh, isLocallyFree := hlf, integrable := ?_ },
    c.isLocallyFreeOfRank, ⟨hcoh, hpure, hrk, fun F _ hF hr => hss F hF hr⟩, c, hc⟩, rfl, rfl⟩
  unfold Scheme.HiggsSheaf.IsIntegrable Scheme.Modules.IsIntegrableOperator
  intros
  exact zero_comp.trans zero_comp.symm

variable [IsAlgClosed H.baseField]

/-- **Uniqueness.** Two Dolbeault moduli spaces of `X` are isomorphic, by exactly one isomorphism
that respects the maps given by families. So the geometry of `M_Dol` is determined by the families,
and not by its points alone.
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
theorem existsUnique_iso (M M' : X.DolbeaultModuliSpace H n) :
    ∃! e : M.space ≅ M'.space, ∀ E, M.classify E ≫ e.hom = M'.classify E := by
  obtain ⟨u, hu, -⟩ := M.universal M'.space M'.classify fun h => M'.classify_pullback h
  obtain ⟨v, hv, -⟩ := M'.universal M.space M.classify fun h => M.classify_pullback h
  have huv : u ≫ v = 𝟙 M.space :=
    (M.universal M.space M.classify fun h => M.classify_pullback h).unique
      (fun E => by rw [← Category.assoc, hu, hv]) fun E => Category.comp_id _
  have hvu : v ≫ u = 𝟙 M'.space :=
    (M'.universal M'.space M'.classify fun h => M'.classify_pullback h).unique
      (fun E => by rw [← Category.assoc, hv, hu]) fun E => Category.comp_id _
  refine ⟨⟨u, v, huv, hvu⟩, hu, fun e he => Iso.ext ?_⟩
  exact (M.universal M'.space M'.classify fun h => M'.classify_pullback h).unique he hu

/-- **The real example.** The Dolbeault moduli space of a point is a point, in each positive rank:
families of bundles on a point are vector bundles on the base, and these are locally trivial.
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
theorem nonempty_and_isIso_of_point {k : Type} [Field k] [IsAlgClosed k] [Algebra k ℂ] {n : ℕ}
    (hn : 0 < n) : Nonempty ((Spec (.of k)).DolbeaultModuliSpace (HilbertDataPoint.data k) n) ∧
      ∀ M : (Spec (.of k)).DolbeaultModuliSpace (HilbertDataPoint.data k) n, IsIso M.space.hom := by
  let P : (Spec (.of k)).DolbeaultModuliSpace (HilbertDataPoint.data k) n := DolbeaultPoint.space hn
  refine ⟨⟨P⟩, fun M => ?_⟩
  obtain ⟨e, -⟩ := existsUnique_iso M P
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have h : e.hom.left = M.space.hom := (Category.comp_id _).symm.trans (Over.w e.hom)
  rwa [← h]

/-- The isomorphism of two Dolbeault moduli spaces respects the points of Higgs bundles that are
members of families.
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
theorem point_comp_eq (M M' : X.DolbeaultModuliSpace H n) (e : M.space ≅ M'.space)
    (he : ∀ E, M.classify E ≫ e.hom = M'.classify E) (E : X.DolbeaultFamily H n) (t)
    (F : X.DolbeaultObject H n) (h : E.family.IsMember t F.1) :
    M.point F ≫ e.hom = M'.point F := by
  rw [← M.classify_member E t F h, ← M'.classify_member E t F h, Category.assoc, he]

/-- S-equivalence: the polystable object with the point of a `θ`-compatible extension
`0 → E' → E → E'' → 0` is, up to isomorphism, its direct sum `D = E' ⊕ E''` when that is
polystable (`[E] = [gr E]`; a non-split extension is not sent to an unrelated point).
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
theorem isomorphic_of_point_eq_extension (M : X.DolbeaultModuliSpace H n)
    (E D F : X.DolbeaultObject H n) (E' E'' : X.HiggsBundle H) (hE' : E'.IsSemiharmonic)
    (hE'' : E''.IsSemiharmonic) (f : E'.sheaf ⟶ E.1.sheaf)
    (g : E.1.sheaf ⟶ E''.sheaf) (w : f ≫ g = 0) (hS : (ShortComplex.mk f g w).ShortExact)
    (hf : E'.field ≫ H.kaehlerTwist.map f = f ≫ E.1.field)
    (hg : E.1.field ≫ H.kaehlerTwist.map g = g ≫ E''.field)
    (e : E'.sheaf ⊞ E''.sheaf ≅ D.1.sheaf)
    (h₁ : E'.field ≫ H.kaehlerTwist.map (biprod.inl ≫ e.hom) = (biprod.inl ≫ e.hom) ≫ D.1.field)
    (h₂ : E''.field ≫ H.kaehlerTwist.map (biprod.inr ≫ e.hom) =
      (biprod.inr ≫ e.hom) ≫ D.1.field)
    (hD : D.1.IsPolystable) (hF : F.1.IsPolystable) (h : M.point F = M.point E) :
    F.1.Isomorphic D.1.toHiggsSheaf :=
  (M.point_eq_iff F D hF hD).1
    (h.trans (M.point_eq_of_shortExact E D E' E'' hE' hE'' f g w hS hf hg e h₁ h₂))

/-- If no Higgs bundle is of semiharmonic type (for example `X = ∅`), then `M_Dol` has no
`k`-points.
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
theorem isEmpty_points (M : X.DolbeaultModuliSpace H n) (h : IsEmpty (X.DolbeaultObject H n)) :
    IsEmpty (Over.mk (𝟙 (Spec (.of H.baseField))) ⟶ M.space) :=
  ⟨fun x => h.elim (M.exists_polystable x).choose⟩

/-- A polystable Higgs bundle with zero Higgs field and one with nonzero Higgs field are
different points of `M_Dol` (the field is not forgotten).
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
theorem point_ne_of_field_eq_zero (M : X.DolbeaultModuliSpace H n)
    (E F : X.DolbeaultObject H n) (hE : E.1.IsPolystable) (hF : F.1.IsPolystable)
    (h0 : E.1.field = 0) (h1 : F.1.field ≠ 0) : M.point E ≠ M.point F := fun h =>
  not_isomorphic_of_field_eq_zero _ _ h0 h1 ((M.point_eq_iff E F hE hF).1 h)

end ComplementaryLemmas.DolbeaultTests

end
