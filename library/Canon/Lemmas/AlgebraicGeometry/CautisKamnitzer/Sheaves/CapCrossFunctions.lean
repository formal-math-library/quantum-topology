/-
Functions on the component of a crossing over the correspondence of a cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusFunctions
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusIdeal

/-!
# Functions on the component of a crossing over the correspondence of a cap

A compatible family on an incidence locus has a value at every related pair of chains, the charts
being a cover, and the value is natural.  For a chain in the correspondence of a cap the pairs over
it are the extensions of its first members by one step, a bundle of projective lines; so such a
family on the component of a crossing over the correspondence is its value on the diagonal, a
complex number.  This is the endomorphism of the sheaf of the component in the proof of the second
Reidemeister move of Cautis and Kamnitzer.

## Main results

* `CautisKamnitzer.exists_pairValue`: the value at a related pair.
* `CautisKamnitzer.exists_sub_algebraMap_mem_capCross`: functions on the component are constants.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N a b n : ℕ} {ha : a ≤ N} {hb : b ≤ N} {Rel : ChainRelation N a N b}
  {x : ∀ U : ChartSet a × ChartSet b, chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2}

/-- The value of a family at a pair of chains agrees with it at all points over the pair. -/
def IsPairValue (x : ∀ U : ChartSet a × ChartSet b, chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2)
    {A : Type} [CommRing A] [Algebra ℂ A] (K : Chain A N a) (L : Chain A N b) (v : A) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (U : ChartSet a × ChartSet b)
    (φ : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 →ₐ[ℂ] B),
    HasChains U φ (K.map f.toRingHom) (L.map f.toRingHom) → φ (x U) = f v

/-- A pair of chains framed by the charts of an open gives a point of it. -/
theorem exists_hasChains_of_isFramedBy (U : ChartSet a × ChartSet b) {A : Type} [CommRing A]
    [Algebra ℂ A] {K : Chain A N a} {L : Chain A N b}
    (hK : ∀ s ∈ chartFrames ha U.1, K.IsFramedBy s)
    (hL : ∀ s ∈ chartFrames hb U.2, L.IsFramedBy s) :
    ∃ φ : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 →ₐ[ℂ] A, HasChains U φ K L := by
  obtain ⟨α, hα, -⟩ := (isUniversalFor_chartChain ha U.1).2 A K hK
  obtain ⟨β, hβ, -⟩ := (isUniversalFor_chartChain hb U.2).2 A L hL
  exact ⟨Algebra.TensorProduct.productMap α β,
    (congrArg (fun f : _ →ₐ[ℂ] A => (chartChain ha U.1).map f.toRingHom)
      (Algebra.TensorProduct.productMap_left α β)).trans hα,
    (congrArg (fun f : _ →ₐ[ℂ] A => (chartChain hb U.2).map f.toRingHom)
      (Algebra.TensorProduct.productMap_right α β)).trans hβ⟩

/-- Near every prime there is a point over a pair of chains. -/
theorem exists_hasChains_away {A : Type} [CommRing A] [Algebra ℂ A] (K : Chain A N a)
    (L : Chain A N b) (q : PrimeSpectrum A) :
    ∃ g ∉ q.asIdeal, ∃ (U : ChartSet a × ChartSet b)
      (φ : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 →ₐ[ℂ] Localization.Away g),
        HasChains U φ (K.map (algebraMap A _)) (L.map (algebraMap A _)) := by
  obtain ⟨g, hg, w, hw⟩ := exists_isFramedBy_stackFrame ha K q
  obtain ⟨g', hg', w', hw'⟩ := exists_isFramedBy_stackFrame hb L q
  let eR : Localization.Away g →+* Localization.Away (g * g') :=
    IsLocalization.Away.awayToAwayRight g g'
  let eL : Localization.Away g' →+* Localization.Away (g * g') :=
    IsLocalization.Away.awayToAwayLeft g' g
  have hR : eR.comp (algebraMap A _) = algebraMap A _ :=
    RingHom.ext fun x => IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away g)
      (P := Localization.Away (g * g')) g g' x
  have hL : eL.comp (algebraMap A _) = algebraMap A _ :=
    RingHom.ext fun x => IsLocalization.Away.awayToAwayLeft_eq (S := Localization.Away g')
      (P := Localization.Away (g * g')) g' g x
  obtain ⟨φ, hφ⟩ := exists_hasChains_of_isFramedBy (A := Localization.Away (g * g'))
    (wordOpen a w, wordOpen b w') (K := K.map (algebraMap A _)) (L := L.map (algebraMap A _))
    (fun s hs => by
      rw [chartFrames_wordOpen ha, Finset.mem_singleton] at hs
      rw [hs, ← hR, ← map_map]
      exact hw.map _)
    (fun s hs => by
      rw [chartFrames_wordOpen hb, Finset.mem_singleton] at hs
      rw [hs, ← hL, ← map_map]
      exact hw'.map _)
  exact ⟨g * g', fun h => (q.2.mem_or_mem h).elim hg hg', (wordOpen a w, wordOpen b w'), φ, hφ⟩

/-- **A compatible family has one value at every related pair.** -/
theorem existsUnique_isPairValue
    (hmap : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B) (K : Chain A N a)
      (L : Chain A N b), Rel A K L → Rel B (K.map f) (L.map f))
    (hx : IsCompatibleFamily ha hb Rel x) {A : Type} [CommRing A] [Algebra ℂ A] (K : Chain A N a)
    (L : Chain A N b) (hKL : Rel A K L) : ∃! v : A, IsPairValue x K L v := by
  choose g hg U φ hφ using exists_hasChains_away (ha := ha) (hb := hb) K L
  have hspan : Ideal.span (Set.range g) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hg ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  have hS : ∀ s : Set.range g, ∃ (V : ChartSet a × ChartSet b)
      (ψ : chartOverlap ha V.1 ⊗[ℂ] chartOverlap hb V.2 →ₐ[ℂ] Localization.Away s.1),
      HasChains V ψ (K.map (algebraMap A _)) (L.map (algebraMap A _)) := by
    rintro ⟨_, q, rfl⟩
    exact ⟨U q, φ q, hφ q⟩
  choose V₀ ψ₀ hψ₀ using hS
  let val (s : Set.range g) : Localization.Away s.1 := ψ₀ s (x (V₀ s))
  obtain ⟨v, hv, -⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top _ hspan val
    fun s t => by
      have hψ := hψ₀ s
      have hψ' := hψ₀ t
      let eR : Localization.Away s.1 →ₐ[ℂ] Localization.Away (s.1 * t.1) :=
        ⟨IsLocalization.Away.awayToAwayRight (S := Localization.Away s.1) s.1 t.1, fun c => by
          rw [IsScalarTower.algebraMap_apply ℂ A (Localization.Away s.1),
            IsScalarTower.algebraMap_apply ℂ A (Localization.Away (s.1 * t.1))]
          exact IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away s.1)
            (P := Localization.Away (s.1 * t.1)) s.1 t.1 _⟩
      let eL : Localization.Away t.1 →ₐ[ℂ] Localization.Away (s.1 * t.1) :=
        ⟨IsLocalization.Away.awayToAwayLeft (S := Localization.Away t.1) t.1 s.1, fun c => by
          rw [IsScalarTower.algebraMap_apply ℂ A (Localization.Away t.1),
            IsScalarTower.algebraMap_apply ℂ A (Localization.Away (s.1 * t.1))]
          exact IsLocalization.Away.awayToAwayLeft_eq (S := Localization.Away t.1)
            (P := Localization.Away (s.1 * t.1)) t.1 s.1 _⟩
      have hR : eR.toRingHom.comp (algebraMap A _) = algebraMap A (Localization.Away (s.1 * t.1)) :=
        RingHom.ext fun x => IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away s.1)
          (P := Localization.Away (s.1 * t.1)) s.1 t.1 x
      have hL : eL.toRingHom.comp (algebraMap A _) = algebraMap A (Localization.Away (s.1 * t.1)) :=
        RingHom.ext fun x => IsLocalization.Away.awayToAwayLeft_eq (S := Localization.Away t.1)
          (P := Localization.Away (s.1 * t.1)) t.1 s.1 x
      have h₁ := hψ.comp eR
      have h₂ := hψ'.comp eL
      rw [map_map, map_map, hR] at h₁
      rw [map_map, map_map, hL] at h₂
      show eR (val s) = eL (val t)
      exact value_eq_of_compatible hx h₁ h₂ (hmap _ _ _ _ _ hKL)
  have hloc : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (q : PrimeSpectrum B),
      ∃ (g' : B), g' ∉ q.asIdeal ∧ ∃ (V : ChartSet a × ChartSet b)
        (ψ : chartOverlap ha V.1 ⊗[ℂ] chartOverlap hb V.2 →ₐ[ℂ] Localization.Away g'),
        HasChains V ψ (K.map ((algebraMap B (Localization.Away g')).comp f.toRingHom))
          (L.map ((algebraMap B (Localization.Away g')).comp f.toRingHom)) ∧
        algebraMap B (Localization.Away g') (f v) = ψ (x V) := by
    intro B _ _ f q
    set p := PrimeSpectrum.comap f.toRingHom q
    have hψ := hψ₀ ⟨g p, p, rfl⟩
    let e := Localization.awayMapₐ f (g p)
    have he : e.toRingHom.comp (algebraMap A _) =
        (algebraMap B (Localization.Away (f (g p)))).comp f.toRingHom :=
      RingHom.ext fun y => by simp [e, IsLocalization.Away.mapₐ, IsLocalization.Away.map]
    have h₁ := hψ.comp e
    rw [map_map, map_map, he] at h₁
    refine ⟨f (g p), hg p, _, e.comp (ψ₀ ⟨g p, p, rfl⟩), h₁, ?_⟩
    show _ = e (val ⟨g p, p, rfl⟩)
    rw [← hv ⟨g p, p, rfl⟩]
    exact (RingHom.congr_fun he v).symm
  refine ⟨v, fun B _ _ f U₀ φ₀ h₀ => Localization.eq_of_forall_exists_away fun q => ?_,
    fun v' hv' => Localization.eq_of_forall_exists_away fun q => ?_⟩
  · obtain ⟨g', hg', V, ψ, hψ, he⟩ := hloc f q
    refine ⟨g', hg', ?_⟩
    rw [he]
    have h₂ := h₀.comp (IsScalarTower.toAlgHom ℂ B (Localization.Away g'))
    rw [map_map, map_map] at h₂
    exact value_eq_of_compatible hx (φ := (IsScalarTower.toAlgHom ℂ B _).comp φ₀) h₂ hψ
      (hmap _ _ _ _ _ hKL)
  · obtain ⟨g', hg', V, ψ, hψ, he⟩ := hloc (AlgHom.id ℂ A) q
    refine ⟨g', hg', ?_⟩
    exact (hv' _ (IsScalarTower.toAlgHom ℂ A (Localization.Away g')) V ψ hψ).symm.trans he.symm

/-- **The value at a related pair.** -/
theorem exists_pairValue
    (hmap : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B) (K : Chain A N a)
      (L : Chain A N b), Rel A K L → Rel B (K.map f) (L.map f))
    (hx : IsCompatibleFamily ha hb Rel x) :
    ∃ v : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (K : Chain A N a) (L : Chain A N b),
        Rel A K L → A,
      (∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
        (K : Chain A N a) (L : Chain A N b) (h : Rel A K L)
        (h' : Rel B (K.map f.toRingHom) (L.map f.toRingHom)),
          v B (K.map f.toRingHom) (L.map f.toRingHom) h' = f (v A K L h)) ∧
      ∀ (U : ChartSet a × ChartSet b) (A : Type) [CommRing A] [Algebra ℂ A]
        (φ : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 →ₐ[ℂ] A) (K : Chain A N a)
        (L : Chain A N b) (h : Rel A K L), HasChains U φ K L → φ (x U) = v A K L h := by
  choose v hv huniq using fun (A : Type) (i : CommRing A) (j : Algebra ℂ A) (K : Chain A N a)
    (L : Chain A N b) (h : Rel A K L) =>
      @existsUnique_isPairValue N a b ha hb Rel x hmap hx A i j K L h
  refine ⟨fun A [i : CommRing A] [j : Algebra ℂ A] K L h => v A i j K L h,
    fun A B i₁ j₁ i₂ j₂ f K L h h' => (huniq B i₂ j₂ _ _ h' _ fun C _ _ g U φ hφ => ?_).symm,
    fun U A i j φ K L h hφ => ?_⟩
  · rw [map_map, map_map] at hφ
    exact hv A i₁ j₁ K L h C (g.comp f) U φ hφ
  · exact hv A i j K L h A (AlgHom.id ℂ A) U φ (by
      rwa [show (AlgHom.id ℂ A).toRingHom = RingHom.id A from rfl, map_id, map_id])

/-- The chain related by a crossing to one in the correspondence of the cap with a given member
between. -/
theorem Chain.exists_crossRel_of_capLocus {A : Type} [CommRing A] {j : ℕ} (hj : j ≤ n)
    (hN : n + 2 ≤ N) {K : Chain A N (n + 2)} (hK : K.member (j + 2) = (K.member j).comap (shift A N))
    (P : Chain A N (j + 1)) (hP : P.truncate = K.take (hj.trans (Nat.le_add_right n 2))) :
    ∃ L : Chain A N (n + 2), CrossRel j K L ∧ L.member (j + 1) = P.member (j + 1) := by
  obtain ⟨M, hM⟩ := CapRel.exists_left hj hN hK
  have hPj : P.member j = M.member j := by
    rw [← member_truncate P le_rfl, hP, member_take _ _ le_rfl, hM.1 j le_rfl]
  obtain ⟨L, hL, hLP⟩ := CapRel.exists_right M hj hN (P.isMemberOfIndex_member le_rfl)
    (hPj ▸ P.member_mono j.le_succ) (hPj ▸ P.map_shift_member (k := j) (by omega))
  refine ⟨L, fun k hk hk' => ?_, hLP⟩
  rcases Nat.lt_or_ge k (j + 1) with h | h
  · rw [hM.1 k (by omega), hL.1 k (by omega)]
  · obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
    rw [hM.2 l (by omega) (by omega), hL.2 l (by omega) (by omega)]

/-- **Functions on the component of a crossing over the correspondence of the cap are
constants.** -/
theorem exists_sub_algebraMap_mem_capCross {j : ℕ} (hj : j ≤ n) {hN : n + 2 ≤ N}
    {x : ∀ U : ChartSet (n + 2) × ChartSet (n + 2), chartOverlap hN U.1 ⊗[ℂ] chartOverlap hN U.2}
    (hx : IsCompatibleFamily hN hN (capCrossRel N (n + 2) j) x) :
    ∃ c : ℂ, ∀ U : ChartSet (n + 2) × ChartSet (n + 2),
      x U - c • 1 ∈ locusIdeal hN hN (capCrossRel N (n + 2) j) U := by
  have hcap : ∀ {A : Type} [CommRing A] {K : Chain A N (n + 2)},
      (K.member (j + 2)).map (shift A N) ≤ K.member j ↔
        K.member (j + 2) = (K.member j).comap (shift A N) := fun {A} _ {K} =>
    ⟨fun h => K.member_eq_comap_of_le K (by omega) (by omega) (by omega) h,
      fun h => h ▸ Submodule.map_comap_le _ _⟩
  have hmap : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B) (K L : Chain A N (n + 2)),
      capCrossRel N (n + 2) j A K L → capCrossRel N (n + 2) j B (K.map f) (L.map f) :=
    fun A B _ _ f K L h =>
      ⟨h.1.map f, hcap.2 (member_map_eq_comap K hj hN (hcap.1 h.2) f)⟩
  obtain ⟨v, hv, hval⟩ := exists_pairValue hmap hx
  -- the value on the diagonal
  obtain ⟨c, hc, -⟩ := existsUnique_of_natural_cap
    (φ := fun A _ _ K h => v A K K ⟨CrossRel.refl j K, hcap.2 h⟩) hj hN
    fun A B _ _ _ _ f K h h' => hv A B f K K _ _
  refine ⟨c, fun U A _ _ φ hφ => ?_⟩
  rw [map_sub, sub_eq_zero, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
  set K := (chartChain hN U.1).map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom
  set L := (chartChain hN U.2).map (φ.comp Algebra.TensorProduct.includeRight).toRingHom
  rw [hval U A φ K L hφ ⟨rfl, rfl⟩, ← hc A K (hcap.1 hφ.2)]
  -- the pairs over `K` are the extensions of its first members
  choose E hE hEP using fun (B : Type) (i : CommRing B) (f : A →+* B) (P : Chain B N (j + 1))
    (hP : P.truncate = (K.take (show j ≤ n + 2 by omega)).map f) =>
      Chain.exists_crossRel_of_capLocus (A := B) hj hN (K := K.map f)
        (member_map_eq_comap K hj hN (hcap.1 hφ.2) f) P hP
  let ψ : ExtensionFun (K.take (show j ≤ n + 2 by omega)) := fun B i f P hP =>
    @v B i (f.comp (algebraMap ℂ A)).toAlgebra (K.map f) (E B i f P hP)
      ⟨hE B i f P hP, hcap.2 (member_map_eq_comap K hj hN (hcap.1 hφ.2) f)⟩
  have hcongr : ∀ {B : Type} [CommRing B] (i i' : Algebra ℂ B) (K₁ K₂ L₁ L₂ : Chain B N (n + 2))
      (h₁ : capCrossRel N (n + 2) j B K₁ L₁) (h₂ : capCrossRel N (n + 2) j B K₂ L₂),
      @algebraMap ℂ B _ _ i = @algebraMap ℂ B _ _ i' → K₁ = K₂ →
      L₁.member (j + 1) = L₂.member (j + 1) → @v B _ i K₁ L₁ h₁ = @v B _ i' K₂ L₂ h₂ := by
    intro B _ i i' K₁ K₂ L₁ L₂ h₁ h₂ hi hK hL
    obtain rfl : i = i' := Algebra.algebra_ext _ _ (RingHom.congr_fun hi)
    subst hK
    obtain rfl : L₁ = L₂ := CrossRel.eq_of_member_eq (a := j)
      (fun k hk hk' => (h₁.1 k hk hk').symm.trans (h₂.1 k hk hk')) hL
    rfl
  have hψ : ψ.IsNatural := by
    intro B B' _ _ f h P hP hP'
    let := (f.comp (algebraMap ℂ A)).toAlgebra
    let := ((h.comp f).comp (algebraMap ℂ A)).toAlgebra
    refine Eq.trans ?_ (hv B B' ⟨h, fun _ => rfl⟩ _ _ _
      (hmap _ _ h _ _ ⟨hE B _ f P hP, hcap.2 (member_map_eq_comap K hj hN (hcap.1 hφ.2) f)⟩))
    refine hcongr _ _ _ _ _ _ _ _ rfl (map_map _ _ _).symm ?_
    rw [hEP, member_map, member_map, hEP]
  obtain ⟨r, hr, -⟩ := existsUnique_of_extension hψ (show j < N by omega)
  have key : ∀ (M : Chain A N (n + 2)) (hM : capCrossRel N (n + 2) j A K M), v A K M hM = r := by
    intro M hM
    have htr : (M.take (show j + 1 ≤ n + 2 by omega)).truncate =
        (K.take (show j ≤ n + 2 by omega)).map (RingHom.id A) := by
      rw [map_id]
      refine ext_member fun k hk => ?_
      rw [member_truncate _ hk, member_take _ _ (by omega), member_take _ _ hk,
        hM.1 k (by omega) (by omega)]
    refine Eq.trans ?_ (hr A (RingHom.id A) _ htr)
    refine hcongr _ _ _ _ _ _ _ _ rfl K.map_id.symm ?_
    rw [hEP, member_take _ _ le_rfl]
  rw [key L hφ, key K]

end CautisKamnitzer

end
