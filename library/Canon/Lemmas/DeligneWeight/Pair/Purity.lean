/-
Hodge filtrations of logarithmic forms on disjoint unions, from their residues.
-/
import Canon.Lemmas.DeligneWeight.Pair.Product
import Canon.Lemmas.DeligneWeight.Purity.ConjugateClasses
import Canon.Lemmas.DeligneWeight.Purity.Conjugation

/-!
# Purity of logarithmic forms

The residues of the logarithmic forms with `m` poles are forms on a closed manifold, where the Hodge
filtration and its conjugate are opposed.  So they are opposed on the cohomology of the graded piece
`m` of the logarithmic forms, also for a disjoint union of manifolds.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.Purity M conj Q m`: the residues of the logarithmic forms,
  with the properties of the Hodge filtration on the closed manifold.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.hodgeAt_cechComplex_product`
-/

open Topology Set

noncomputable section

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u u' w v₁ v₂ v₃ v₄

open LocalFiltration

/-- **Purity** of the logarithmic forms with `m` poles: they have residues on a closed manifold,
where the Hodge filtration and its conjugate are opposed. -/
structure Purity {Y : Type u'} [TopologicalSpace Y] {L : LocalComplex.{u', v₁} Y}
    (M : LocalComplex.{u', v₂} Y) {F : LocalComplex.{u', v₃} Y} (conj : F.Hom F)
    (Q : L.LocalFiltration) (m : ℤ) where
  /-- The logarithmic forms with their residues. -/
  R : LocalComplex.{u', v₄} Y
  /-- The forms on the closed manifold. -/
  S : LocalComplex.{u', v₄} Y
  /-- The residues. -/
  residues : Residues L M F R S m
  /-- The conjugation of the forms on the closed manifold. -/
  conjS : S.Hom S
  isConjugation : residues.IsConjugation conj conjS
  /-- The Hodge filtration of the forms with their residues. -/
  QR : R.LocalFiltration
  /-- The Hodge filtration of the forms on the closed manifold. -/
  QS : S.LocalFiltration
  log_mem : ∀ {a V x}, x ∈ QR.Q a V → residues.log.f x ∈ Q.Q a V
  residue_mem : ∀ {a V x}, x ∈ QR.Q a V → residues.residue.f x ∈ QS.Q a V
  isLocalQuasiIso_log : ∀ a, (mapStep log_mem a).IsLocalQuasiIso m
  isLocalQuasiIso_residue : ∀ a, (mapStep residue_mem a).IsLocalQuasiIso m
  isFine : ∀ a, (QS.step a).IsFine
  isBoundedBelow_R : R.IsBoundedBelow
  isBoundedBelow_S : S.IsBoundedBelow
  hodgeAt : S.globalComplex.HodgeAt (fun a => QS.Q a univ)
    (fun n => FilteredComplex.SpectralEquiv.graph conjS.globalHom n m) m

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {ι : Type w} [Finite ι]
  {Y : ι → Type u'} [∀ i, TopologicalSpace (Y i)] {j : ∀ i, Y i → X}
  {L : ∀ i, LocalComplex.{u', v₁} (Y i)} {M : ∀ i, LocalComplex.{u', v₂} (Y i)}
  {F : ∀ i, LocalComplex.{u', v₃} (Y i)} {toLog : ∀ i, (M i).Hom (L i)}
  {toSmooth : ∀ i, (M i).Hom (F i).truncate} {conj : ∀ i, (F i).Hom (F i)}
  {Q : ∀ i, (L i).LocalFiltration} {m : ℤ}

omit [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [∀ i, TopologicalSpace (Y i)] in
/-- Finitely many complexes that are bounded below have a common bound. -/
theorem exists_forall_isBoundedBelow (h : ∀ i, (F i).IsBoundedBelow) (m : ℤ) :
    ∃ k, ∀ i V n, n < k → ∀ a ∈ (F i).P V n m, a ∈ (F i).P V n (m - 1) := by
  choose k hk using fun i => h i m
  obtain ⟨l, hl⟩ := Finite.exists_ge k
  exact ⟨l, fun i V n hn => hk i V n (hn.trans_le (hl i))⟩

/-- **Purity** of the logarithmic forms on the parts of a disjoint union gives the conditions on a
Hodge filtration of their Čech complex. -/
theorem hodgeAt_cechComplex_product (hj : IsOpenEmbedding fun y : Σ i, Y i => j y.1 y.2)
    (hs : ∀ x, ∃ i y, j i y = x) (hL : ∀ i, (L i).IsBoundedBelow) (hM : ∀ i, (M i).IsBoundedBelow)
    (hF : ∀ i, (F i).IsBoundedBelow) (h : ∀ i, Purity.{u', v₁, v₂, v₃, v₄} (M i) (conj i) (Q i) m)
    (hlog : ∀ i, (h i).residues.toLog = toLog i)
    (hsmooth : ∀ i, (h i).residues.toSmooth = toSmooth i)
    (hsmooth' : ∀ i, (toSmooth i).IsLocalQuasiIso m)
    {h₁ : (Hom.product j toLog).cechHom.IsQuasiIso}
    {h₂ : (Hom.product j toSmooth).cechHom.IsQuasiIso}
    {h₃ : (Hom.product j fun i => (conj i).truncate).cechHom.IsQuasiIso} :
    (LocalComplex.product j L).cechComplex.HodgeAt (LocalFiltration.product j Q).cech
      (fun n => (FilteredComplex.SpectralEquiv.conjugation h₁ h₂ h₃).rel n m) m := by
  obtain rfl : (fun i => (h i).residues.toLog) = toLog := funext hlog
  obtain rfl : (fun i => (h i).residues.toSmooth) = toSmooth := funext hsmooth
  have hR := fun i => (h i).isBoundedBelow_R
  have hS := fun i => (h i).isBoundedBelow_S
  -- the residues
  have hρ := filteredBijective_cechHom (isLocalQuasiIso_mapStep_product hj hs fun i a =>
    (h i).isLocalQuasiIso_log a) (isBoundedBelow_product j hR) (isBoundedBelow_product j hL)
  have hσ := filteredBijective_cechHom (isLocalQuasiIso_mapStep_product hj hs fun i a =>
    (h i).isLocalQuasiIso_residue a) (isBoundedBelow_product j hR) (isBoundedBelow_product j hS)
  refine hodgeAt_cechComplex hρ hσ (filteredBijective_constHom (isFine_step_product
    (fun i => (hj.comp .sigmaMk).continuous) fun i => (h i).isFine) (isBoundedBelow_product j hS))
    (hodgeAt_globalComplex_product j fun i => (h i).hodgeAt)
    (FilteredComplex.SpectralEquiv.conjugation h₁ h₂ h₃).mem_rel fun {n x y} hx hy => ?_
  -- the conjugation
  obtain ⟨k₁, hk₁⟩ := exists_forall_isBoundedBelow hM m
  obtain ⟨k₂, hk₂⟩ := exists_forall_isBoundedBelow hF 0
  obtain ⟨k₃, hk₃⟩ := exists_forall_isBoundedBelow hR m
  obtain ⟨k₄, hk₄⟩ := exists_forall_isBoundedBelow hS m
  have hT i V n (hn : n < k₂) a (ha : a ∈ (F i).truncate.P V n m) :
      a ∈ (F i).truncate.P V n (m - 1) :=
    mem_truncate_of_vanish (by simpa using hk₂ i V n hn a ha.1)
  have ha := (Hom.isLocalQuasiIso_product hj hs fun i =>
    (h i).residues.isLocalQuasiIso_truncatedForm).bijectiveBetween (k := min (min k₁ k₂) k₃)
      (fun V n hn z hz i => ⟨by
        simpa using hk₃ i _ n (by omega) _ (by simpa using (hz i).1), by
        simpa using hT i _ n (by omega) _ (by simpa using (hz i).2)⟩)
      fun V n hn z hz i => hk₁ i _ n (by omega) _ (hz i)
  have hq := (Hom.isLocalQuasiIso_product hj hs fun i =>
    ResidueRelation.isLocalQuasiIso_fstHom (R := (h i).residues.relation)
      (fun x N hN w hw hdw => Residues.exists_mem_near (hsmooth' i) hN hw hdw)
      fun x c hc => Residues.exists_mem_of_near_zero (hsmooth' i) hc).bijectiveBetween
        (k := min k₂ k₄) (fun V n hn p hp i => by
          have hp := hp i
          simp only [AddSubgroup.mem_inf, AddSubgroup.mem_iInf] at hp ⊢
          exact ⟨⟨by simpa using hT i _ n (by omega) _ (by simpa using hp.1.1),
            hk₄ i _ n (by omega) _ hp.1.2⟩, hp.2⟩)
        fun V n hn z hz i => hT i _ n (by omega) _ (hz i)
  exact FilteredComplex.SpectralEquiv.mem_rel_conjugation_iff
    (a := (Hom.product j fun i => (h i).residues.truncatedForm).cechHom)
    (b := (Hom.product j fun i => (h i).residues.truncatedIncl).cechHom)
    (e := (Hom.product j fun i => (h i).residues.truncatedSmooth).cechHom)
    (q := (Hom.product j fun i => (h i).residues.relation.fstHom).cechHom)
    (s := (Hom.product j fun i => (h i).residues.relation.sndHom).cechHom)
    (cQ := (Hom.product j fun i => Residues.conjugate (h i).isConjugation).cechHom)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ha
    (hρ.bijectiveBetween (LocalFiltration.cech_zero _) (LocalFiltration.cech_zero _)) hq
    (hσ.bijectiveBetween (LocalFiltration.cech_zero _) (LocalFiltration.cech_zero _)) hx hy

end FurtherNotions.DeligneWeight.LocalComplex

end
