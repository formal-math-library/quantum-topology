/-
The inputs of the differential of the flavours at a regular path.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.HAT.Finiteness
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.DualMaps

/-!
# The differential of the flavours at a regular path

On a diagram with one basepoint the discs of index one with given multiplicities at the marked
points are finitely many at a regular path, and their domains are not negative.  A set of
exponents in which two comparable ones are equal is finite, so a set of multiplicities at the
basepoint has finitely many discs when their domains form such a set.  We say that a set of
generators has a domain antichain when two classes between its members of one index and one
multiplicity at the basepoints with comparable domains have one domain; this holds on an
admissible diagram (Ozsváth and Szabó, Lemma 4.13), and for one Spin^c structure it is what weak
admissibility for that structure gives.  The antichain is strong when this holds whatever the
multiplicities at the basepoints, as strong admissibility gives (ibid., Lemma 4.14).  With
vanishing parities the counts then square to zero.

## Main definitions

* `FloerAnalysis.FlavourLevels.HasDomainAntichain D S`: comparable domains are equal.
* `FloerAnalysis.FlavourLevels.HasStrongDomainAntichain D S`: with any multiplicities at the
  basepoints.

## Main results

* `FloerAnalysis.DiscLevels.finite_of_exponent_antichain`: the finiteness.
* `FloerAnalysis.AnalyticData.finite_levelDisc`: finitely many discs of each multiplicity.
* `FloerAnalysis.AnalyticData.levelInputs_univ`: the inputs of the flavours.
* `FloerAnalysis.FlavourLevels.hasDomainAntichain_of_isAdmissible`: admissible diagrams.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis

namespace DiscLevels

/-- **Finiteness from an antichain of exponents.**  When each exponent has finitely many points,
so has a set of points in which comparable exponents are equal. -/
theorem finite_of_exponent_antichain {T : Type*} {l : ℕ} (e : T → Fin l →₀ ℕ)
    (hfin : ∀ k, Finite {t : T // e t = k}) (P : T → Prop)
    (hanti : ∀ t t', P t → P t' → e t ≤ e t' → e t = e t') : Finite {t : T // P t} := by
  set f : {t : T // P t} → Fin l → ℕ := fun t => ⇑(e t.1)
  have hE : (range f).Finite := by
    refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
    rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ hne hle
    exact hne (congrArg (fun k : Fin l →₀ ℕ => ⇑k) (hanti t.1 t'.1 t.2 t'.2 hle) :)
  have := hE.to_subtype
  have := fun k : range f => hfin (Finsupp.equivFunOnFinite.symm k.1)
  refine Finite.of_injective (β := Σ k : range f,
      {t : T // e t = Finsupp.equivFunOnFinite.symm k.1})
    (fun t => ⟨⟨f t, t, rfl⟩, t.1, (Finsupp.equivFunOnFinite.symm_apply_apply _).symm⟩) ?_
  intro t t' h
  exact Subtype.ext (congrArg (fun s => s.2.1) h :)

end DiscLevels

namespace FlavourLevels

/-- Two classes between generators of `S` of one index and one multiplicity at each basepoint
whose domains are comparable off the circles have one domain there. -/
def HasDomainAntichain (D : PointedDiagram) (S : Set D.Generator) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ (φ φ' : Cls D.lower D.upper x y) (f f' : D.Surface → ℤ) (μ : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f' →
    (∀ i, f (D.w i) = f' (D.w i)) →
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≤ f' q) →
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = f' q

/-- Two classes between generators of `S` of one index whose domains are comparable off the
circles have one domain there, whatever their multiplicities at the basepoints. -/
def HasStrongDomainAntichain (D : PointedDiagram) (S : Set D.Generator) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ (φ φ' : Cls D.lower D.upper x y) (f f' : D.Surface → ℤ) (μ : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f' →
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≤ f' q) →
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = f' q

/-- A strong antichain is an antichain. -/
theorem HasStrongDomainAntichain.hasDomainAntichain {D : PointedDiagram} {S : Set D.Generator}
    (h : HasStrongDomainAntichain D S) : HasDomainAntichain D S :=
  fun x hx y hy φ φ' f f' μ hμ hμ' hf hf' _ => h x hx y hy φ φ' f f' μ hμ hμ' hf hf'

/-- **An admissible diagram has a domain antichain on every set of generators.** -/
theorem hasDomainAntichain_of_isAdmissible {D : PointedDiagram} (hadm : D.IsAdmissible)
    (S : Set D.Generator) : HasDomainAntichain D S :=
  fun _ _ _ _ _ _ _ _ _ _ _ hf hf' hw hle q hq => Eq.symm <| sub_eq_zero.1 <|
    hadm _ (D.isPeriodicDomain_sub hf hf' hw)
      (fun p hp => sub_nonneg.2 (hle p hp.2)) q ⟨mem_univ _, hq⟩

end FlavourLevels

namespace AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : D.target.Path D.d} (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
  (hreg : D.IsMinusRegular p J) (hk : D.k = 1) (m : Fin D.k)
  {l : ℕ} {w : Fin l → D.Surface} (hw : range w = A.marked)

include hw in
omit [Fact (1 ≤ p)] in
/-- Two classes that are not negative at the marked points and have comparable exponents have
comparable domains off the circles, and one exponent when the domains are equal there. -/
theorem exists_isDomain_le_of_exponent_le {x y : Gen D.lower D.upper}
    {φ φ' : Cls D.lower D.upper x y}
    (hpos : ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ r → 0 ≤ r)
    (hpos' : ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ' r → 0 ≤ r)
    (hle : exponent D.lower D.upper w φ ≤ exponent D.lower D.upper w φ') :
    ∃ f f' : D.Surface → ℤ, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f' ∧
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≤ f' q) ∧
      ((∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = f' q) →
        exponent D.lower D.upper w φ = exponent D.lower D.upper w φ') := by
  have hoff := A.mem_offCurves_of_range_eq hw
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨f', hf'⟩ := exists_isDomain φ'
  have hval : ∀ (ψ : Cls D.lower D.upper x y) (g : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ g →
      (∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) ψ r → 0 ≤ r) →
        ∀ i, (exponent D.lower D.upper w ψ i : ℤ) = g (w i) := by
    intro ψ g hg hψ i
    have hgi := (hg _ (hoff i) _).2 rfl
    rw [exponent_apply hoff hgi, Int.toNat_of_nonneg (hψ i _ hgi)]
  have hper := IsDomain.isPeriodicDomain_sub (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) hf hf' (B := ∅) (by simp)
  have hnn : ∀ z ∈ A.marked, 0 ≤ (f' - f) z := by
    rintro z hz
    obtain ⟨i, rfl⟩ : z ∈ range w := hw.symm ▸ hz
    rw [Pi.sub_apply, ← hval φ f hf hpos, ← hval φ' f' hf' hpos']
    exact sub_nonneg.2 (Int.ofNat_le.2 (hle i))
  refine ⟨f, f', hf, hf', fun q hq => sub_nonneg.1
    (nonneg_of_nonneg_marked A.meetsEveryRegion hper.1 hnn q ⟨mem_univ _, hq⟩), fun heq => ?_⟩
  refine Finsupp.ext fun i => ?_
  have := heq (w i) (hoff i)
  rw [← hval φ f hf hpos, ← hval φ' f' hf' hpos'] at this
  exact_mod_cast this

include hk hw in
omit [Fact (1 ≤ p)] in
/-- Two classes of one index and one multiplicity at the basepoint between generators with a
domain antichain, not negative at the marked points and with comparable exponents, have one
exponent. -/
theorem exponent_eq_of_le {S : Set D.Generator} (hS : FlavourLevels.HasDomainAntichain D S)
    {x y : Gen D.lower D.upper} (hx : x ∈ S) (hy : y ∈ S) {φ φ' : Cls D.lower D.upper x y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ)
    (hpos : ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ r → 0 ≤ r)
    (hpos' : ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ' r → 0 ≤ r)
    {n : ℤ} (ht : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n)
    (ht' : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ' n)
    (hle : exponent D.lower D.upper w φ ≤ exponent D.lower D.upper w φ') :
    exponent D.lower D.upper w φ = exponent D.lower D.upper w φ' := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨f, f', hf, hf', hle', heq⟩ := A.exists_isDomain_le_of_exponent_le hw hpos hpos' hle
  exact heq (hS x hx y hy φ φ' f f' μ hμ hμ' hf hf' (fun j => by
    rw [Subsingleton.elim j m, ← (hf _ (D.w_notMem m) n).1 ht, ← (hf' _ (D.w_notMem m) n).1 ht'])
    hle')

include hw in
omit [Fact (1 ≤ p)] in
/-- With a strong antichain the multiplicities at the basepoint need not agree. -/
theorem exponent_eq_of_le_of_strong {S : Set D.Generator}
    (hS : FlavourLevels.HasStrongDomainAntichain D S) {x y : Gen D.lower D.upper} (hx : x ∈ S)
    (hy : y ∈ S) {φ φ' : Cls D.lower D.upper x y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ)
    (hpos : ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ r → 0 ≤ r)
    (hpos' : ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ' r → 0 ≤ r)
    (hle : exponent D.lower D.upper w φ ≤ exponent D.lower D.upper w φ') :
    exponent D.lower D.upper w φ = exponent D.lower D.upper w φ' := by
  obtain ⟨f, f', hf, hf', hle', heq⟩ := A.exists_isDomain_le_of_exponent_le hw hpos hpos' hle
  exact heq (hS x hx y hy φ φ' f f' μ hμ hμ' hf hf' hle')

include hp hp' hJ hreg hk hw in
/-- Each multiplicity at the basepoint has finitely many discs of index one between generators
with a domain antichain, whatever the parities. -/
theorem finite_levelDisc {S : Set D.Generator} (hS : FlavourLevels.HasDomainAntichain D S)
    {x y : Gen D.lower D.upper} (hx : x ∈ S) (hy : y ∈ S) (n : ℤ) :
    Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n) :=
  DiscLevels.finite_of_exponent_antichain (T := Disc D.lower D.upper J x y)
    (fun t => exponent D.lower D.upper w t.1.1)
    ((A.squareInputs hp hp' hJ hreg hk hw).finite x y)
    (fun t => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n)
    fun t t' ht ht' => A.exponent_eq_of_le hk m hw hS hx hy t.1.2 t'.1.2
      (fun i => (A.squareInputs hp hp' hJ hreg hk hw).nonneg _ _ _ ⟨_, t.2.2⟩ i)
      (fun i => (A.squareInputs hp hp' hJ hreg hk hw).nonneg _ _ _ ⟨_, t'.2.2⟩ i) ht ht'

include hp hp' hJ hreg hk hw in
/-- **The inputs of the flavours at a regular path**, from a domain antichain, closedness under
classes and vanishing parities. -/
theorem levelInputs {G : Set D.Generator} (hG : FlavourLevels.HasDomainAntichain D G)
    (hclosed : ∀ x y : Gen D.lower D.upper, x ∈ G → Nonempty (Cls D.lower D.upper x y) → y ∈ G)
    (hparity : ∀ x ∈ G, parity D.lower D.upper J x = 0) :
    DiscLevels.Inputs D.lower D.upper (D.w m) J G where
  off := D.w_notMem m
  finite x hx y hy n := A.finite_levelDisc hp hp' hJ hreg hk m hw hG hx hy n
  nonneg := by
    rintro x y φ ⟨-, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) hn
  even := (A.squareInputs hp hp' hJ hreg hk hw).even
  parity_eq_zero := hparity
  closed := hclosed

include hp hp' hJ hreg hk hw in
/-- **The inputs of the flavours on an admissible diagram**, on all generators. -/
theorem levelInputs_univ (hadm : D.IsAdmissible)
    (hparity : ∀ x, parity D.lower D.upper J x = 0) :
    DiscLevels.Inputs D.lower D.upper (D.w m) J univ :=
  A.levelInputs hp hp' hJ hreg hk m hw (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ)
    (fun _ _ _ _ => mem_univ _) fun x _ => hparity x

/-- The marked points of the data can be listed. -/
theorem exists_range_eq_marked : ∃ (l : ℕ) (w : Fin l → D.Surface), range w = A.marked := by
  obtain ⟨J₀, ⟨hfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, hw⟩ := hfin.fin_embedding
  exact ⟨l, w, hw⟩

end AnalyticData

end FloerAnalysis
