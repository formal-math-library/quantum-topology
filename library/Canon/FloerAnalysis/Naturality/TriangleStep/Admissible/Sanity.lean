/-
Tests for the admissibility of triple-diagrams.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.Admissible
import Canon.HeegaardFloer.TwoHandleTriple.Sanity
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.ChernSplice
import Canon.Lemmas.FloerAnalysis.Naturality.TripleAdmissible
import Canon.Lemmas.FloerAnalysis.SphereCircle.WavePeriodic
import Canon.Lemmas.FloerAnalysis.TripleDiagram.CornerBasepoint
import Mathlib.Tactic

/-!
# Tests for `Canon.FloerAnalysis.Naturality.TriangleStep.Admissible`

* Characteristic vectors: two of them differ by even values, and twice a linear function may be
  added. The first Chern class of a class of triangles is one of them, and its values on the doubly
  periodic domains are those of the `Spin^c` structures of the corners.  The complex projective
  plane with the opposite orientation, less two balls, has one for every odd value on its generator.
* Laws: the pairs of a weakly admissible triple-diagram are admissible diagrams, strong
  admissibility implies weak admissibility for the structure, for a structure that is torsion on the
  boundary the two agree, and the conditions for the four flavours.  On an admissible
  triple-diagram only finitely many translates of a domain are not negative.
* The triple-diagram of three waves on the Heegaard torus of `S² × S¹`: each two of them cross twice
  and bound periodic domains.  With the basepoint over all waves it is weakly admissible, and
  strongly so for some structures only; with the basepoint between them it is the other way round.
* Three circles of the torus that meet one another once have no doubly periodic domain but zero, so
  their triple-diagram is admissible, whatever the signs of its triply periodic domain.
-/

noncomputable section

namespace FloerAnalysis

namespace TripleAdmissibleSanity

open scoped Manifold ContDiff
open Set hiding inclusion
open HeegaardFloer

section Vectors

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {P : S → ℤ}

/-- Law: a characteristic vector is determined by its values on the triply periodic domains. -/
theorem vector_ext {K K' : CharacteristicVector a b c z}
    (h : ∀ P, IsTriplyPeriodicDomain a b c z P → K P = K' P) : K = K' := by
  have : K.toFun = K'.toFun := funext fun P => by
    by_cases hP : IsTriplyPeriodicDomain a b c z P
    · exact h P hP
    · rw [K.eq_zero P hP, K'.eq_zero P hP]
  cases K
  cases K'
  congr

/-- Law: a characteristic vector has opposite values on opposite classes. -/
theorem map_neg (K : CharacteristicVector a b c z) (hP : IsTriplyPeriodicDomain a b c z P) :
    K (-P) = -K P :=
  K.map_neg hP

/-- Law: it has the value zero on a domain that vanishes off the circles. -/
theorem map_eq_zero (K : CharacteristicVector a b c z) (hP : IsTriplyPeriodicDomain a b c z P)
    (h : ∀ p ∈ offTriple a b c, P p = 0) : K P = 0 :=
  (K.congr P 0 hP isTriplyPeriodicDomain_zero h).trans K.map_zero

/-- Law: the values of two characteristic vectors differ by an even number. -/
theorem even_sub_vectors (K K' : CharacteristicVector a b c z)
    (hP : IsTriplyPeriodicDomain a b c z P) : Even (K P - K' P) := by
  obtain ⟨q, hq⟩ := hP.exists_intersectionPairing hP
  have := (K.even_sub P q hq).sub (K'.even_sub P q hq)
  rwa [sub_sub_sub_cancel_right] at this

/-- Law: adding twice a linear function to a characteristic vector gives another one, as a class in
the second cohomology acts on the `Spin^c` structures. -/
theorem exists_add_two_mul (K : CharacteristicVector a b c z) (h : (S → ℤ) → ℤ)
    (hadd : ∀ P Q, h (P + Q) = h P + h Q) (hcongr : ∀ P Q, EqOn P Q (offTriple a b c) → h P = h Q) :
    ∃ K' : CharacteristicVector a b c z,
      ∀ P, IsTriplyPeriodicDomain a b c z P → K' P = K P + 2 * h P := by
  classical
  refine ⟨⟨fun P => if IsTriplyPeriodicDomain a b c z P then K P + 2 * h P else 0,
    fun P hP => if_neg hP, fun P Q hP hQ => ?_, fun P Q hP hQ e => ?_, fun P q hq => ?_⟩,
    fun P hP => if_pos hP⟩
  · rw [if_pos hP, if_pos hQ, if_pos (hP.add hQ), K.map_add P Q hP hQ, hadd]
    ring
  · rw [if_pos hP, if_pos hQ, K.congr P Q hP hQ e, hcongr P Q e]
  · obtain ⟨ja, jb, jc, -, -, -, hP, -⟩ := id hq
    rw [if_pos ⟨ja, jb, jc, hP⟩, add_sub_right_comm]
    exact (K.even_sub P q hq).add (even_two_mul _)

end Vectors

section ChernClasses

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}

/-- Link with the first Chern classes of classes of triangles: the values `⟨c₁(s_z(ψ)), H(P)⟩` are
those of exactly one characteristic vector. -/
theorem existsUnique_chernClass (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃! K : CharacteristicVector a b c z, ∀ P, IsTriplyPeriodicDomain a b c z P →
      ∀ l, HasTriangleChernPairing z ψ P l ↔ l = K P := by
  classical
  obtain ⟨L, hL, hcongr, -⟩ := FurtherNotions.ChernSquare.exists_functional hd hT ψ
  have hv : ∀ P (hP : IsTriplyPeriodicDomain a b c z P),
      (if h : IsTriplyPeriodicDomain a b c z P then L ⟨P, h⟩ else 0) = L ⟨P, hP⟩ :=
    fun P hP => dif_pos hP
  refine ⟨⟨fun P => if h : IsTriplyPeriodicDomain a b c z P then L ⟨P, h⟩ else 0,
    fun P hP => dif_neg hP, fun P Q hP hQ => ?_, fun P Q hP hQ e => ?_, fun P q hq => ?_⟩,
    fun P hP l => (hL ⟨P, hP⟩ l).trans (Eq.congr_right (hv P hP).symm), fun K' hK' =>
      vector_ext fun P hP => ?_⟩
  · rw [hv P hP, hv Q hQ, hv _ (hP.add hQ), ← map_add]
    rfl
  · rw [hv P hP, hv Q hQ]
    exact hcongr _ _ e
  · have hP := hq.isTriplyPeriodicDomain.1
    have := FurtherNotions.ChernSquare.even_add hd hT ((hL ⟨P, hP⟩ _).2 rfl) hq
    rw [hv P hP, Int.even_sub]
    exact Int.even_add.1 this
  · exact ((hL ⟨P, hP⟩ _).1 ((hK' P hP _).2 rfl)).trans (hv P hP).symm

/-- A way `T` of changing classes of triangles that adds `P` to their domains and `μ` to their
index, and keeps the pairing with `P`, shows that this pairing is `μ`. -/
theorem pairing_eq_of_translate (hT : IsPointedTriple a b c z) (hd : 0 < d) {P : S → ℤ} {k μ : ℤ}
    (hP : IsTriplyPeriodicDomain a b c z P)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    (T : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v →
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (hk : HasTriangleChernPairing z (T ψ) P k)
    (hm : ∀ ψ, ∀ p ∈ offTriple a b c, ∀ n, IsTriangleMultiplicity p ψ n →
      IsTriangleMultiplicity p (T ψ) (n + P p))
    (hi : ∀ ψ ν, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ ν →
      IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) (T ψ) (ν + μ)) : k = μ := by
  obtain ⟨L, hL, -, -⟩ := FurtherNotions.ChernSquare.exists_functional hd hT (T ψ)
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := id hT
  have hz : z ∈ offTriple a b c := fun h => h.elim (fun h => h.elim ha.2.2.2 hb.2.2.2) hc.2.2.2
  have hoff : ∀ p ∈ offTriple a b c, ∃ n, IsTriangleMultiplicity p ψ n := fun p hp => by
    obtain ⟨h₁, h₂, h₃⟩ := FloerTheory.NegativeDefinite.notMem_of_mem_offTriple hp
    exact exists_isTriangleMultiplicity h₁ h₂ h₃ ψ
  obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex ha.isCurveFamily hb.isCurveFamily
    hc.isCurveFamily hab.crosses hbc.crosses hac.crosses ψ
  obtain ⟨n, hn⟩ := hoff z hz
  have hPz : P z = 0 := by
    obtain ⟨_, _, _, h⟩ := hP
    exact h.2.1
  refine ((hL ⟨P, hP⟩ k).1 hk).trans ((hL ⟨P, hP⟩ μ).1 ⟨T (T ψ), ψ, ν + μ + μ - 2 * n, ν - 2 * n,
    ⟨0, fun p hp => ?_⟩, ⟨0, fun p hp => ?_⟩, ⟨_, _, hi _ _ (hi _ _ hν), ?_, rfl⟩,
    ⟨_, _, hν, hn, rfl⟩, by ring⟩).symm
  · obtain ⟨m, hm'⟩ := hoff p hp
    exact ⟨_, hm _ p hp _ hm', by simpa using hm _ p hp _ (hm _ p hp _ hm')⟩
  · obtain ⟨m, hm'⟩ := hoff p hp
    exact ⟨_, hm _ p hp _ hm', by simpa using hm'⟩
  · have := hm _ z hz _ (hm _ z hz _ hn)
    rwa [hPz, add_zero, add_zero] at this

/-- Link with the boundary components: let `K` be the first Chern class of the class `ψ` of
triangles.  On a doubly periodic domain it has the value `μ(γ)`, for `γ` the class of discs with
this domain from the corner of `ψ` on the two tori to itself.  This is the value of the first Chern
class of the `Spin^c` structure of that corner, the restriction of that of `ψ`. -/
theorem chernClass_eq_index (hT : IsPointedTriple a b c z) (hd : 0 < d)
    {K : CharacteristicVector a b c z}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    (hK : ∀ P, IsTriplyPeriodicDomain a b c z P → HasTriangleChernPairing z ψ P (K P))
    {P : S → ℤ} {μ : ℤ} :
    (∀ γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x,
      IsDoublyPeriodicDomain a b z P → IsDomain (range ∘ a) (range ∘ b) γ P →
        IsMaslovIndex (range ∘ a) (range ∘ b) γ μ → K P = μ) ∧
      (∀ γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) y y,
        IsDoublyPeriodicDomain b c z P → IsDomain (range ∘ b) (range ∘ c) γ P →
          IsMaslovIndex (range ∘ b) (range ∘ c) γ μ → K P = μ) ∧
      ∀ γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v,
        IsDoublyPeriodicDomain a c z P → IsDomain (range ∘ a) (range ∘ c) γ P →
          IsMaslovIndex (range ∘ a) (range ∘ c) γ μ → K P = μ := by
  obtain ⟨-, ha₀, hb₀, hc₀, hab, hac, hbc, -⟩ := id hT
  have ha := ha₀.isCurveFamily
  have hb := hb₀.isCurveFamily
  have hc := hc₀.isCurveFamily
  have hz : z ∈ offTriple a b c := fun h => h.elim (fun h => h.elim ha₀.2.2.2 hb₀.2.2.2) hc₀.2.2.2
  have hoff : ∀ p ∈ offTriple a b c, (∀ k, p ∉ (range ∘ a) k) ∧ (∀ k, p ∉ (range ∘ b) k) ∧
      ∀ k, p ∉ (range ∘ c) k := fun p hp => FloerTheory.NegativeDefinite.notMem_of_mem_offTriple hp
  obtain ⟨hP₁, hP₂, hP₃⟩ := hT.isTriplyPeriodicDomain (P := P)
  refine ⟨fun γ h hγ hμ => ?_, fun γ h hγ hμ => ?_, fun γ h hγ hμ => ?_⟩
  · refine pairing_eq_of_translate hT hd (hP₁ h) (spliceFirst γ)
      (FloerTheory.NegativeDefinite.hasTriangleChernPairing_spliceFirst ha hb hc hab.crosses
        hbc.crosses hac.crosses hz γ (hK P (hP₁ h))) (fun ψ p hp n hn => ?_) fun ψ ν hν => ?_
    · rw [add_comm]
      exact isTriangleMultiplicity_spliceFirst (hoff p hp).1 (hoff p hp).2.1 (hoff p hp).2.2
        ((hγ p (fun h => hp (Or.inl h)) _).2 rfl) hn
    · rw [add_comm]
      exact Polygon.isTriangleIndex_spliceFirst ha hb hc hab.crosses hbc.crosses hac.crosses hμ hν
  · refine pairing_eq_of_translate hT hd (hP₂ h) (spliceSecond γ)
      (FloerTheory.NegativeDefinite.hasTriangleChernPairing_spliceSecond ha hb hc hab.crosses
        hbc.crosses hac.crosses hz γ (hK P (hP₂ h))) (fun ψ p hp n hn => ?_) fun ψ ν hν => ?_
    · rw [add_comm]
      exact isTriangleMultiplicity_spliceSecond (hoff p hp).1 (hoff p hp).2.1 (hoff p hp).2.2
        ((hγ p (fun h => hp (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)) _).2 rfl) hn
    · rw [add_comm]
      exact Polygon.isTriangleIndex_spliceSecond ha hb hc hab.crosses hbc.crosses hac.crosses hμ hν
  · refine pairing_eq_of_translate hT hd (hP₃ h) (spliceThird · γ)
      (FloerTheory.NegativeDefinite.hasTriangleChernPairing_spliceThird ha hb hc hab.crosses
        hbc.crosses hac.crosses hz γ (hK P (hP₃ h))) (fun ψ p hp n hn => ?_) fun ψ ν hν => ?_
    · exact isTriangleMultiplicity_spliceThird (hoff p hp).1 (hoff p hp).2.1 (hoff p hp).2.2 hn
        ((hγ p (fun h => hp (h.elim (fun h => Or.inl (Or.inl h)) Or.inr)) _).2 rfl)
    · exact Polygon.isTriangleIndex_spliceThird ha hb hc hab.crosses hbc.crosses hac.crosses hν hμ

open TwoHandleTripleSanity ScaledTriangle TorusTriple

/-- Value: the four-manifold of the triple of `-1` surgery on the unknot is the complex projective
plane with the opposite orientation, less two balls.  It has exactly one characteristic vector for
every odd value on the generator of its second homology, and none for an even value. -/
theorem existsUnique_vector_iff_odd (m : ℤ) :
    (∃! K : CharacteristicVector curveA curveB curveC basepoint, K domain = m) ↔ Odd m := by
  have hdom : IsTriplyPeriodicDomain curveA curveB curveC basepoint domain :=
    ⟨_, _, _, hasPeriodicBoundary_domain⟩
  constructor
  · rintro ⟨K, rfl, -⟩
    have := K.even_sub _ _ hasIntersectionPairing_domain
    rw [sub_neg_eq_add] at this
    simpa using this.sub_odd odd_one
  · rintro ⟨n, rfl⟩
    obtain ⟨K, hK, -⟩ := existsUnique_chernClass ((isTwoHandleTriple_iff 1).2 rfl).1 one_pos
      (scaledClass (-n - 1))
    have hv := (hK domain hdom _).1 ((hasTriangleChernPairing_iff (fun _ _ => (one_mul _).symm)
      (-n - 1) _).2 rfl)
    refine ⟨K, hv.symm.trans (by ring), fun K' hK' => vector_ext fun P hP => ?_⟩
    obtain ⟨j, hj⟩ := (isTriplyPeriodicDomain_iff P).1 hP
    have key : ∀ K : CharacteristicVector curveA curveB curveC basepoint, K P = j * K domain :=
      fun K => by
        let L : FurtherNotions.ChernSquare.domains curveA curveB curveC basepoint →+ ℤ :=
          AddMonoidHom.mk' (fun P => K P) fun P Q => K.map_add _ _ P.2 Q.2
        refine (K.congr P _ hP (j • (⟨domain, hdom⟩ :
          FurtherNotions.ChernSquare.domains curveA curveB curveC basepoint)).2 fun p hp => ?_).trans
            ((map_zsmul L j ⟨domain, hdom⟩).trans (smul_eq_mul _ _))
        exact hj p hp
    rw [key, key, hK', ← hv]
    ring

end ChernClasses

section Laws

open CurveFamily DomainBoundary

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {K : CharacteristicVector a b c z} {P : S → ℤ} {f : Flavour}

/-- Law: a triple-diagram is weakly admissible when all its triply periodic domains that are not
zero have coefficients of both signs. -/
theorem isWeaklyAdmissibleTriple_of_forall (h : ∀ P, IsTriplyPeriodicDomain a b c z P →
    (∃ p ∈ offTriple a b c, P p ≠ 0) →
      (∃ p ∈ offTriple a b c, 0 < P p) ∧ ∃ p ∈ offTriple a b c, P p < 0) :
    IsWeaklyAdmissibleTriple a b c z :=
  fun P _ _ _ hP => h P hP.1 hP.2.1

/-- Law: each two families of a weakly admissible triple-diagram are an admissible diagram. -/
theorem isAdmissibleDiagram_of_weakly (hT : IsPointedTriple a b c z)
    (h : IsWeaklyAdmissibleTriple a b c z) :
    Manifold3.IsAdmissibleDiagram univ a b {z} ∧ Manifold3.IsAdmissibleDiagram univ b c {z} ∧
      Manifold3.IsAdmissibleDiagram univ a c {z} := by
  have := hT.1.compactSpace
  have := hT.1.t2Space
  have ha := hT.2.1.isCurveFamily
  have hb := hT.2.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  have h0 : ∀ {a b : Fin d → Circle → S}, IsDoublyPeriodicDomain a b z 0 :=
    isDoublyPeriodicDomain_zero
  have key : ∀ {a' b' c' : Fin d → Circle → S}, IsCurveFamily a' → IsCurveFamily b' →
      IsCurveFamily c' → offTriple a b c = offTriple a' b' c' →
      (∀ P, IsDoublyPeriodicDomain a' b' z P → ∃ P₁ P₂ P₃, IsDoublyPeriodicDomain a b z P₁ ∧
        IsDoublyPeriodicDomain b c z P₂ ∧ IsDoublyPeriodicDomain a c z P₃ ∧ P = P₁ + P₂ + P₃) →
      Manifold3.IsAdmissibleDiagram univ a' b' {z} := by
    intro a' b' c' ha' hb' hc' ho hs P hP hn y hy
    by_contra hne
    obtain ⟨p, hp, hpP, hpab⟩ := (dense_compl_iUnion_range hc').inter_nhds_nonempty
      ((eventually_eq_of_regions (isClosed_curves ha') (isClosed_curves hb')
        (eq_on_regions_of_isPeriodicDomain hP) hy.2).and
          (((isClosed_curves ha').union (isClosed_curves hb')).isOpen_compl.mem_nhds hy.2))
    obtain ⟨P₁, P₂, P₃, h₁, h₂, h₃, rfl⟩ := hs P hP
    obtain ⟨-, r, hr, hlt⟩ := h _ P₁ P₂ P₃ ⟨hT.isTriplyPeriodicDomain_sum h₁ h₂ h₃,
      ⟨p, ho ▸ fun h' => h'.elim hpab hp, fun e => hne (hpP.symm.trans e)⟩, h₁, h₂, h₃, rfl⟩
    exact (hn r ⟨trivial, fun h' => (ho ▸ hr) (Or.inl h')⟩).not_gt hlt
  exact ⟨key ha hb hc rfl fun P hP => ⟨P, 0, 0, hP, h0, h0, by simp⟩,
    key hb hc ha (by simp only [offTriple, union_comm, union_left_comm])
      fun P hP => ⟨0, P, 0, h0, hP, h0, by simp⟩,
    key ha hc hb (by simp only [offTriple, union_right_comm])
      fun P hP => ⟨0, 0, P, h0, h0, hP, by simp⟩⟩

/-- Law: a weakly admissible triple-diagram is weakly admissible for every structure, and so is a
strongly admissible one for its structure. -/
theorem isWeaklyAdmissibleTripleFor_of (hT : IsPointedTriple a b c z)
    (h : IsWeaklyAdmissibleTriple a b c z ∨ IsStronglyAdmissibleTriple K) :
    IsWeaklyAdmissibleTripleFor K :=
  h.elim (·.toStructure) (·.isWeaklyAdmissibleTripleFor hT)

/-- Values: the conditions for the four flavours. -/
theorem isTriangleAdmissibleFor_flavours :
    (IsTriangleAdmissibleFor K .hat ↔ IsWeaklyAdmissibleTriple a b c z) ∧
      (IsTriangleAdmissibleFor K .plus ↔
        IsWeaklyAdmissibleTriple a b c z ∧ IsStronglyAdmissiblePair K) ∧
      (IsTriangleAdmissibleFor K .minus ↔ IsStronglyAdmissibleTriple K) ∧
      (IsTriangleAdmissibleFor K .infinity ↔ IsStronglyAdmissibleTriple K) := by
  have h₁ : ({0} : Set ℤ) ≠ Ici 0 := fun h => by simpa using h.superset (mem_Ici.2 zero_le_one)
  have h₂ : (Iio 0 : Set ℤ) ≠ Ici 0 := fun h => by simpa using h.superset self_mem_Ici
  have h₃ : (univ : Set ℤ) ≠ Ici 0 := fun h => by simpa using h.subset (mem_univ (-1))
  simp [IsTriangleAdmissibleFor, Flavour.hat, Flavour.plus, Flavour.minus, Flavour.infinity, h₁, h₂,
    h₃]

/-- Law: strong admissibility is enough for every flavour relative to the structure. -/
theorem isTriangleAdmissibleFor_of_strongly (hT : IsPointedTriple a b c z)
    (h : IsStronglyAdmissibleTriple K) (f : Flavour) : IsTriangleAdmissibleFor K f true :=
  h.isTriangleAdmissibleFor hT f

/-- Law: for a structure that is torsion on the boundary all flavours ask for weak admissibility. -/
theorem isTriangleAdmissibleFor_torsion_iff (hT : IsPointedTriple a b c z)
    (hK : ∀ P P₁ P₂ P₃, IsDoublyPeriodicSum a b c z P P₁ P₂ P₃ → K P₁ + K P₂ + K P₃ = 0) :
    (IsTriangleAdmissibleFor K f true ↔ IsWeaklyAdmissibleTriple a b c z) ∧
      (IsTriangleAdmissibleFor K f ↔ IsWeaklyAdmissibleTriple a b c z) := by
  have h := isTriangleAdmissibleFor_iff_of_torsion (f := f) hT hK
  refine ⟨h, fun h' => h.1 h'.relative, fun h' => ?_⟩
  obtain ⟨h₁, -, h₃⟩ := h.2 h'
  exact ⟨h₁, fun _ => h', h₃⟩

/-- Law, the use of admissibility (Lemmas 8.9 and 8.10 of the source): add to a function all sums of
doubly periodic domains and read it at points in all regions.  On a weakly admissible triple-diagram
only finitely many of the results are not negative; on one that is weakly admissible for a structure,
and so on one that is strongly admissible for it, this holds of the sums on which its first Chern
class has a given value. -/
theorem finite_nonneg_translates (hT : IsPointedTriple a b c z) (D : S → ℤ) {F : Finset S}
    (hF : ∀ q ∈ F, q ∈ offTriple a b c)
    (hmeet : ∀ p ∈ offTriple a b c, ∃ q ∈ F, q ∈ connectedComponentIn (offTriple a b c) p) :
    (IsWeaklyAdmissibleTriple a b c z → {E : F → ℕ | ∃ P₁ P₂ P₃, IsDoublyPeriodicDomain a b z P₁ ∧
      IsDoublyPeriodicDomain b c z P₂ ∧ IsDoublyPeriodicDomain a c z P₃ ∧
        ∀ q : F, (E q : ℤ) = D q + (P₁ + P₂ + P₃) q}.Finite) ∧
    (IsWeaklyAdmissibleTripleFor K ∨ IsStronglyAdmissibleTriple K → ∀ k : ℤ, {E : F → ℕ |
      ∃ P₁ P₂ P₃, IsDoublyPeriodicDomain a b z P₁ ∧ IsDoublyPeriodicDomain b c z P₂ ∧
        IsDoublyPeriodicDomain a c z P₃ ∧ K P₁ + K P₂ + K P₃ = k ∧
          ∀ q : F, (E q : ℤ) = D q + (P₁ + P₂ + P₃) q}.Finite) := by
  have hsub : ∀ {a b : Fin d → Circle → S} {P R : S → ℤ}, IsDoublyPeriodicDomain a b z P →
      IsDoublyPeriodicDomain a b z R → IsDoublyPeriodicDomain a b z (P + -R) := fun hP hR =>
    Manifold3.IsPeriodicDomain.add (hP.mono (empty_subset _)) (hR.neg.mono (empty_subset _))
      fun y hy => by rw [hP.2.1 y hy, hR.neg.2.1 y hy, add_zero]
  -- no two different results are comparable
  have key : ∀ Q : (S → ℤ) → (S → ℤ) → (S → ℤ) → Prop,
      (∀ P₁ P₂ P₃ R₁ R₂ R₃, Q P₁ P₂ P₃ → Q R₁ R₂ R₃ → ∀ P,
        IsDoublyPeriodicSum a b c z P (P₁ + -R₁) (P₂ + -R₂) (P₃ + -R₃) →
          ∃ p ∈ offTriple a b c, 0 < P p) →
      {E : F → ℕ | ∃ P₁ P₂ P₃, IsDoublyPeriodicDomain a b z P₁ ∧ IsDoublyPeriodicDomain b c z P₂ ∧
        IsDoublyPeriodicDomain a c z P₃ ∧ Q P₁ P₂ P₃ ∧
          ∀ q : F, (E q : ℤ) = D q + (P₁ + P₂ + P₃) q}.Finite := fun Q hQ => by
    refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
    rintro E ⟨P₁, P₂, P₃, h₁, h₂, h₃, hP, hE⟩ E' ⟨R₁, R₂, R₃, k₁, k₂, k₃, hR, hE'⟩ hne hle
    have ht := hT.isTriplyPeriodicDomain_sum (hsub h₁ k₁) (hsub h₂ k₂) (hsub h₃ k₃)
    obtain ⟨q, hq⟩ := Function.ne_iff.1 hne
    have hval : ∀ q : F, (P₁ + -R₁ + (P₂ + -R₂) + (P₃ + -R₃)) q = E q - E' q := fun q => by
      rw [hE, hE']
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    obtain ⟨p, hp, hlt⟩ := hQ _ _ _ _ _ _ hP hR _ ⟨ht, ⟨q, hF q q.2, by rw [hval]; omega⟩,
      hsub h₁ k₁, hsub h₂ k₂, hsub h₃ k₃, rfl⟩
    obtain ⟨r, hr, hrp⟩ := hmeet p hp
    obtain ⟨_, _, _, hc, -⟩ := ht
    rw [← hc p hp r hrp, hval ⟨r, hr⟩] at hlt
    have : E ⟨r, hr⟩ ≤ E' ⟨r, hr⟩ := hle ⟨r, hr⟩
    omega
  refine ⟨fun h => ?_, fun h k => ?_⟩
  · refine (key (fun _ _ _ => True) fun _ _ _ _ _ _ _ _ P hs => (h _ _ _ _ hs).1).subset ?_
    rintro E ⟨P₁, P₂, P₃, h₁, h₂, h₃, hE⟩
    exact ⟨P₁, P₂, P₃, h₁, h₂, h₃, trivial, hE⟩
  · replace h : IsWeaklyAdmissibleTripleFor K := h.elim id (·.isWeaklyAdmissibleTripleFor hT)
    refine (key (fun P₁ P₂ P₃ => K P₁ + K P₂ + K P₃ = k ∧ IsDoublyPeriodicDomain a b z P₁ ∧
      IsDoublyPeriodicDomain b c z P₂ ∧ IsDoublyPeriodicDomain a c z P₃)
      fun P₁ P₂ P₃ R₁ R₂ R₃ hP hR P hs => ?_).subset ?_
    · obtain ⟨hk, h₁, h₂, h₃⟩ := hP
      obtain ⟨hk', k₁, k₂, k₃⟩ := hR
      have hK : ∀ {P R : S → ℤ}, IsTriplyPeriodicDomain a b c z P →
          IsTriplyPeriodicDomain a b c z R → K (P + -R) = K P - K R := fun hP hR => by
        rw [K.map_add _ _ hP hR.neg, K.map_neg hR, sub_eq_add_neg]
      exact (h _ _ _ _ hs (by
        rw [hK (hT.isTriplyPeriodicDomain.1 h₁) (hT.isTriplyPeriodicDomain.1 k₁),
          hK (hT.isTriplyPeriodicDomain.2.1 h₂) (hT.isTriplyPeriodicDomain.2.1 k₂),
          hK (hT.isTriplyPeriodicDomain.2.2 h₃) (hT.isTriplyPeriodicDomain.2.2 k₃)]
        linarith)).1
    · rintro E ⟨P₁, P₂, P₃, h₁, h₂, h₃, hk, hE⟩
      exact ⟨P₁, P₂, P₃, h₁, h₂, h₃, ⟨hk, h₁, h₂, h₃⟩, hE⟩

end Laws

section Waves

open SphereCircleWaves

/-- The points over all three waves. -/
abbrev outer : AngleTorus := regionPoint false false false

/-- The points over the first wave and under the other two. -/
abbrev lens : AngleTorus := regionPoint false true true

variable {z : AngleTorus} {i j k : Bool}

/-- The characteristic vector of the triple-diagram of three waves that is twice the value of a
domain in the region that lies over (`false`) or under (`true`) each of them. -/
abbrev vector (z : AngleTorus) (i j k : Bool) :
    CharacteristicVector (curve 0) (curve Complex.I) (curve vertex) z :=
  .twiceAt (algebraicIntersection_curve _ _) (regionPoint_mem i j k)

/-- Value: strong admissibility in terms of the jumps across the waves. -/
theorem isStronglyAdmissibleTriple_iff (hz : z ∈ waveRegions) :
    IsStronglyAdmissibleTriple (vector z i j k) ↔ ∀ l m n : ℤ, l + m + n = 0 →
      (∃ p ∈ waveRegions, level l m n p ≠ level l m n z) → ∀ N : ℕ,
        level l m n (regionPoint i j k) - level l m n z = N →
          ∃ p ∈ waveRegions, level l m n z + N < level l m n p := by
  refine (forall_sum_iff hz (regionPoint_mem i j k) (Q := fun P v => ∀ N : ℕ, v = 2 * N →
    ∃ p ∈ waveRegions, (N : ℤ) < P p) fun P P' v h hP N hN => ?_).trans ?_
  · obtain ⟨p, hp, h'⟩ := hP N hN
    exact ⟨p, hp, h hp ▸ h'⟩
  · refine forall_congr' fun l => forall_congr' fun m => forall_congr' fun n => imp_congr_right
      fun _ => imp_congr_right fun _ => forall_congr' fun N => imp_congr (by omega) ?_
    exact exists_congr fun p => and_congr_right fun _ => by beta_reduce; omega

/-- Value: weak admissibility for the structure in terms of the jumps. -/
theorem isWeaklyAdmissibleTripleFor_iff (hz : z ∈ waveRegions) :
    IsWeaklyAdmissibleTripleFor (vector z i j k) ↔ ∀ l m n : ℤ, l + m + n = 0 →
      (∃ p ∈ waveRegions, level l m n p ≠ level l m n z) →
        level l m n (regionPoint i j k) = level l m n z →
          (∃ p ∈ waveRegions, level l m n z < level l m n p) ∧
            ∃ p ∈ waveRegions, level l m n p < level l m n z := by
  refine (forall_sum_iff hz (regionPoint_mem i j k) (Q := fun P v => v = 0 →
    (∃ p ∈ waveRegions, 0 < P p) ∧ ∃ p ∈ waveRegions, P p < 0) fun P P' v h hP hv => ?_).trans ?_
  · obtain ⟨⟨p, hp, h'⟩, p', hp', h''⟩ := hP hv
    exact ⟨⟨p, hp, h hp ▸ h'⟩, p', hp', h hp' ▸ h''⟩
  · refine forall_congr' fun l => forall_congr' fun m => forall_congr' fun n => imp_congr_right
      fun _ => imp_congr_right fun _ => imp_congr (by omega) ?_
    exact and_congr (exists_congr fun p => and_congr_right fun _ => by beta_reduce; omega)
      (exists_congr fun p => and_congr_right fun _ => by beta_reduce; omega)

/-- Value: weak admissibility in terms of the jumps. -/
theorem isWeaklyAdmissibleTriple_iff (hz : z ∈ waveRegions) :
    IsWeaklyAdmissibleTriple (curve 0) (curve Complex.I) (curve vertex) z ↔
      ∀ l m n : ℤ, l + m + n = 0 → (∃ p ∈ waveRegions, level l m n p ≠ level l m n z) →
        (∃ p ∈ waveRegions, level l m n z < level l m n p) ∧
          ∃ p ∈ waveRegions, level l m n p < level l m n z := by
  refine (forall_sum_iff hz hz (Q := fun P _ => (∃ p ∈ waveRegions, 0 < P p) ∧
    ∃ p ∈ waveRegions, P p < 0) fun P P' k h hP => ?_).trans ?_
  · obtain ⟨⟨p, hp, h'⟩, p', hp', h''⟩ := hP
    exact ⟨⟨p, hp, h hp ▸ h'⟩, p', hp', h hp' ▸ h''⟩
  · refine forall_congr' fun l => forall_congr' fun m => forall_congr' fun n => imp_congr_right
      fun _ => imp_congr_right fun _ => ?_
    exact and_congr (exists_congr fun p => and_congr_right fun _ => by beta_reduce; omega)
      (exists_congr fun p => and_congr_right fun _ => by beta_reduce; omega)

/-- Value: the condition on the pair of the last two waves, in terms of the jumps. -/
theorem isStronglyAdmissiblePair_iff (hz : z ∈ waveRegions) :
    IsStronglyAdmissiblePair (vector z i j k) ↔ ∀ m : ℤ,
      (∃ p ∈ waveRegions, level 0 m (-m) p ≠ level 0 m (-m) z) → ∀ N : ℕ,
        level 0 m (-m) (regionPoint i j k) - level 0 m (-m) z = N →
          ∃ p ∈ waveRegions, level 0 m (-m) z + N < level 0 m (-m) p := by
  refine (forall_pair_iff hz (regionPoint_mem i j k) (Q := fun P v => ∀ N : ℕ, v = 2 * N →
    ∃ p ∈ waveRegions, (N : ℤ) < P p) fun P P' v h hP N hN => ?_).trans ?_
  · obtain ⟨p, hp, h'⟩ := hP N hN
    exact ⟨p, hp, h hp ▸ h'⟩
  · refine forall_congr' fun m => imp_congr_right fun _ => forall_congr' fun N =>
      imp_congr (by omega) ?_
    exact exists_congr fun p => and_congr_right fun _ => by beta_reduce; omega

/-- Values: with the basepoint over all waves the triple-diagram is weakly admissible.  With the
first Chern class zero it is strongly admissible; when the class is twice the value under one of the
waves alone, it is not, as a domain with values between `-1` and `1` has the value two. -/
theorem outer_admissible :
    IsWeaklyAdmissibleTriple (curve 0) (curve Complex.I) (curve vertex) outer ∧
      IsStronglyAdmissibleTriple (vector outer false false false) ∧
      ¬ IsStronglyAdmissibleTriple (vector outer true false false) ∧
      ¬ IsStronglyAdmissibleTriple (vector outer false true false) := by
  have hne : ∀ l m n y, (∃ p ∈ waveRegions, level l m n p ≠ y) ↔ _ := fun l m n y =>
    exists_mem_regions_iff (Q := (· ≠ y))
  have hlt : ∀ l m n y, (∃ p ∈ waveRegions, level l m n p < y) ↔ _ := fun l m n y =>
    exists_mem_regions_iff (Q := (· < y))
  have hz := regionPoint_mem false false false
  rw [isWeaklyAdmissibleTriple_iff hz, isStronglyAdmissibleTriple_iff hz,
    isStronglyAdmissibleTriple_iff hz, isStronglyAdmissibleTriple_iff hz]
  simp only [level_regionPoint, hne, hlt, exists_mem_regions_iff, Bool.exists_bool,
    Bool.false_eq_true, if_true, if_false, zero_add, add_zero]
  refine ⟨fun l m n _ _ => by omega, fun l m n _ _ N hN => by omega, fun h => ?_, fun h => ?_⟩
  · have := h 1 (-1) 0 (by norm_num) (by norm_num) 1 (by norm_num)
    omega
  · have := h 0 1 (-1) (by norm_num) (by norm_num) 1 (by norm_num)
    omega

/-- Value: for the class that is twice the value over all waves the triple-diagram is strongly
admissible with every basepoint. -/
theorem isStronglyAdmissibleTriple_over (hz : z ∈ waveRegions) :
    IsStronglyAdmissibleTriple (vector z false false false) := by
  have hne : ∀ l m n y, (∃ p ∈ waveRegions, level l m n p ≠ y) ↔ _ := fun l m n y =>
    exists_mem_regions_iff (Q := (· ≠ y))
  rw [isStronglyAdmissibleTriple_iff hz]
  intro l m n h0 hp N hN
  have hy := exists_mem_regions_iff.1 ⟨z, hz, Eq.refl (level l m n z)⟩
  rw [hne] at hp
  rw [exists_mem_regions_iff]
  rw [level_regionPoint] at hN
  generalize level l m n z = y at hp hN hy
  simp only [Bool.exists_bool, Bool.false_eq_true, if_true, if_false, zero_add, add_zero]
    at hp hN hy ⊢
  omega

/-- Value: but with the basepoint over the first wave and under the other two it is not weakly
admissible, not even for the structures whose first Chern class is zero. -/
theorem not_isWeaklyAdmissibleTriple_lens :
    ¬ IsWeaklyAdmissibleTriple (curve 0) (curve Complex.I) (curve vertex) lens ∧
      ¬ IsWeaklyAdmissibleTripleFor (vector lens false true true) := by
  have hne : ∀ l m n y, (∃ p ∈ waveRegions, level l m n p ≠ y) ↔ _ := fun l m n y =>
    exists_mem_regions_iff (Q := (· ≠ y))
  have hlt : ∀ l m n y, (∃ p ∈ waveRegions, level l m n p < y) ↔ _ := fun l m n y =>
    exists_mem_regions_iff (Q := (· < y))
  rw [isWeaklyAdmissibleTriple_iff (regionPoint_mem _ _ _),
    isWeaklyAdmissibleTripleFor_iff (regionPoint_mem _ _ _)]
  simp only [level_regionPoint, hne, hlt, exists_mem_regions_iff, Bool.exists_bool,
    Bool.false_eq_true, if_true, if_false, zero_add, add_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 1 (-1) 0 (by norm_num) (by norm_num)
    omega
  · have := h 1 (-1) 0 (by norm_num) (by norm_num) trivial
    omega

/-- Values: with the basepoint over all waves and the class that is twice the value under the first
wave alone the triple-diagram is admissible for hat and `+`, but not for `-` and `∞`. -/
theorem isTriangleAdmissibleFor_outer :
    IsTriangleAdmissibleFor (vector outer true false false) .hat ∧
      IsTriangleAdmissibleFor (vector outer true false false) .plus ∧
      ¬ IsTriangleAdmissibleFor (vector outer true false false) .minus ∧
      ¬ IsTriangleAdmissibleFor (vector outer true false false) .infinity := by
  have hne : ∀ l m n y, (∃ p ∈ waveRegions, level l m n p ≠ y) ↔ _ := fun l m n y =>
    exists_mem_regions_iff (Q := (· ≠ y))
  obtain ⟨hw, -, hs, -⟩ := outer_admissible
  simp only [isTriangleAdmissibleFor_flavours]
  refine ⟨hw, ⟨hw, ?_⟩, hs, hs⟩
  rw [isStronglyAdmissiblePair_iff (regionPoint_mem _ _ _)]
  simp only [level_regionPoint, hne, exists_mem_regions_iff, Bool.exists_bool,
    Bool.false_eq_true, if_true, if_false, zero_add, add_zero]
  exact fun m _ N hN => by omega

/-- Value: for twice the value under the second wave alone it is admissible for hat but not for `+`,
as the pair of the last two waves is not strongly admissible. -/
theorem not_isTriangleAdmissibleFor_plus :
    IsTriangleAdmissibleFor (vector outer false true false) .hat ∧
      ¬ IsTriangleAdmissibleFor (vector outer false true false) .plus := by
  have hne : ∀ l m n y, (∃ p ∈ waveRegions, level l m n p ≠ y) ↔ _ := fun l m n y =>
    exists_mem_regions_iff (Q := (· ≠ y))
  have h₂ : ¬ IsStronglyAdmissiblePair (vector outer false true false) := by
    rw [isStronglyAdmissiblePair_iff (regionPoint_mem _ _ _)]
    simp only [level_regionPoint, hne, exists_mem_regions_iff, Bool.exists_bool,
      Bool.false_eq_true, if_true, if_false, zero_add, add_zero]
    intro h
    have := h 1 (by norm_num) 1 (by norm_num)
    omega
  simp only [isTriangleAdmissibleFor_flavours]
  exact ⟨outer_admissible.1, fun h => h₂ h.2⟩

/-- Values: with the basepoint over the first wave and under the other two and the class that is
twice the value over all waves it is the other way round: the triple-diagram is admissible for `-`
and `∞`, and for all flavours relative to the structure. -/
theorem isTriangleAdmissibleFor_lens :
    ¬ IsTriangleAdmissibleFor (vector lens false false false) .hat ∧
      ¬ IsTriangleAdmissibleFor (vector lens false false false) .plus ∧
      IsTriangleAdmissibleFor (vector lens false false false) .minus ∧
      IsTriangleAdmissibleFor (vector lens false false false) .infinity ∧
      ∀ f, IsTriangleAdmissibleFor (vector lens false false false) f true := by
  have hs := isStronglyAdmissibleTriple_over (regionPoint_mem false true true)
  have hw := not_isWeaklyAdmissibleTriple_lens.1
  simp only [isTriangleAdmissibleFor_flavours]
  exact ⟨hw, fun h => hw h.1, hs, hs,
    hs.isTriangleAdmissibleFor (isPointedTriple (regionPoint_mem _ _ _))⟩

end Waves

section Corner

open CornerBasepoint ScaledTriangle

/-- Example: triply periodic domains that are no sums of doubly periodic ones do not count.  Three
circles of the torus that meet one another once have no doubly periodic domain but zero, so with any
basepoint their triple-diagram is admissible; with the basepoint in a triangle it has a triply
periodic domain that is not zero and has no negative coefficient. -/
theorem exists_admissible_of_nonneg_domain :
    IsTripleDiagram curveA curveB curveC corner ∧
      IsWeaklyAdmissibleTriple curveA curveB curveC corner ∧
      (∀ K : CharacteristicVector curveA curveB curveC corner, IsStronglyAdmissibleTriple K) ∧
      ∃ Q, IsTriplyPeriodicDomain curveA curveB curveC corner Q ∧
        (∃ p ∈ offTriple curveA curveB curveC, 0 < Q p) ∧
        ∀ p ∈ offTriple curveA curveB curveC, 0 ≤ Q p := by
  have hT := CornerBasepoint.isPointedTriple corner_mem
  have key : ∀ {P P₁ P₂ P₃}, ¬ IsDoublyPeriodicSum curveA curveB curveC corner P P₁ P₂ P₃ := by
    rintro _ P₁ P₂ P₃ ⟨-, ⟨p, hp, hne⟩, h₁, h₂, h₃, rfl⟩
    exact hne (sum_eq_zero h₁ h₂ h₃ hp)
  exact ⟨⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩, fun _ _ _ _ h => absurd h key,
    fun _ _ _ _ _ h => absurd h key, _, CornerBasepoint.isTriplyPeriodicDomain _, domain_nonneg.2,
    domain_nonneg.1⟩

end Corner

end TripleAdmissibleSanity

end FloerAnalysis

end
