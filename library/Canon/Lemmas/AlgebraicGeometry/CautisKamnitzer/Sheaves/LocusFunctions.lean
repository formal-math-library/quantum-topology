/-
Functions on incidence loci over the chart diagram.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.GlobalSections

/-!
# Functions on incidence loci over the chart diagram

A family of functions on the products of intersections of charts, compatible under restriction
modulo the ideals of a locus, takes at a pair of related chains one value, whatever open contains
it.  For a locus of equal chains this gives functions of chains chart by chart, so on the diagonal
and on its part over the correspondence of a cap such a family is one complex number modulo the
ideals.  These are the scalars in the proofs of the second and third Reidemeister moves of Cautis
and Kamnitzer.

## Main results

* `CautisKamnitzer.value_eq_of_compatible`: the value is independent of the open.
* `CautisKamnitzer.exists_chartFun`: the chart by chart function of a family.
* `CautisKamnitzer.exists_sub_algebraMap_mem_diagonal`
* `CautisKamnitzer.exists_sub_algebraMap_mem_capDiagonal`
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N a b n : ℕ} {ha : a ≤ N} {hb : b ≤ N} {Rel : ChainRelation N a N b}

/-- The pair of chains at a point of a product of intersections of charts. -/
def HasChains (U : ChartSet a × ChartSet b) {A : Type} [CommRing A] [Algebra ℂ A]
    (φ : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 →ₐ[ℂ] A) (K : Chain A N a)
    (L : Chain A N b) : Prop :=
  (chartChain ha U.1).map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom = K ∧
    (chartChain hb U.2).map (φ.comp Algebra.TensorProduct.includeRight).toRingHom = L

/-- An algebra map carries a point to a point. -/
theorem HasChains.comp {U : ChartSet a × ChartSet b} {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] {φ : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 →ₐ[ℂ] A}
    {K : Chain A N a} {L : Chain A N b} (h : HasChains U φ K L) (f : A →ₐ[ℂ] B) :
    HasChains U (f.comp φ) (K.map f.toRingHom) (L.map f.toRingHom) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨by rw [map_map]; rfl, by rw [map_map]; rfl⟩

/-- Families of functions that restriction keeps modulo the ideals of a locus. -/
def IsCompatibleFamily (ha : a ≤ N) (hb : b ≤ N) (Rel : ChainRelation N a N b)
    (x : ∀ U : ChartSet a × ChartSet b, chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2) : Prop :=
  ∀ (U V : ChartSet a × ChartSet b) (h : U ≤ V),
    Algebra.TensorProduct.map (chartRes ha h.1) (chartRes hb h.2) (x U) - x V ∈
      locusIdeal ha hb Rel V

/-- The charts of a union. -/
theorem mem_chartFrames_union (hn : n ≤ N) {U V : ChartSet n} {s : Frame N n}
    (hs : s ∈ chartFrames hn ⟨U.1 ∪ V.1, U.2.mono Finset.subset_union_left⟩) :
    s ∈ chartFrames hn U ∨ s ∈ chartFrames hn V := by
  rwa [chartFrames, Finset.image_union, Finset.mem_union] at hs

/-- **The value at a related pair is independent of the open.** -/
theorem value_eq_of_compatible
    {x : ∀ U : ChartSet a × ChartSet b, chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2}
    (hx : IsCompatibleFamily ha hb Rel x) {U U' : ChartSet a × ChartSet b} {A : Type} [CommRing A]
    [Algebra ℂ A] {φ : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 →ₐ[ℂ] A}
    {φ' : chartOverlap ha U'.1 ⊗[ℂ] chartOverlap hb U'.2 →ₐ[ℂ] A} {K : Chain A N a}
    {L : Chain A N b} (hφ : HasChains U φ K L) (hφ' : HasChains U' φ' K L) (hrel : Rel A K L) :
    φ (x U) = φ' (x U') := by
  let V : ChartSet a × ChartSet b :=
    (⟨U.1.1 ∪ U'.1.1, U.1.2.mono Finset.subset_union_left⟩,
      ⟨U.2.1 ∪ U'.2.1, U.2.2.mono Finset.subset_union_left⟩)
  obtain ⟨α, hα, -⟩ := (isUniversalFor_chartChain ha V.1).2 A K fun s hs =>
    (mem_chartFrames_union ha hs).elim
      (fun h => hφ.1 ▸ ((isUniversalFor_chartChain ha U.1).1 s h).map _)
      fun h => hφ'.1 ▸ ((isUniversalFor_chartChain ha U'.1).1 s h).map _
  obtain ⟨β, hβ, -⟩ := (isUniversalFor_chartChain hb V.2).2 A L fun s hs =>
    (mem_chartFrames_union hb hs).elim
      (fun h => hφ.2 ▸ ((isUniversalFor_chartChain hb U.2).1 s h).map _)
      fun h => hφ'.2 ▸ ((isUniversalFor_chartChain hb U'.2).1 s h).map _
  let ψ := Algebra.TensorProduct.productMap α β
  have key : ∀ (W : ChartSet a × ChartSet b) (h : W ≤ V)
      (χ : chartOverlap ha W.1 ⊗[ℂ] chartOverlap hb W.2 →ₐ[ℂ] A),
      HasChains W χ K L → χ (x W) = ψ (x V) := by
    intro W h χ hχ
    have hχ' : ψ.comp (Algebra.TensorProduct.map (chartRes ha h.1) (chartRes hb h.2)) = χ := by
      have h₁ : α.comp (chartRes ha h.1) = χ.comp Algebra.TensorProduct.includeLeft :=
        (isUniversalFor_chartChain ha W.1).algHom_ext
          (((map_comp_chartRes ha h.1 α).trans hα).trans hχ.1.symm)
      have h₂ : β.comp (chartRes hb h.2) = χ.comp Algebra.TensorProduct.includeRight :=
        (isUniversalFor_chartChain hb W.2).algHom_ext
          (((map_comp_chartRes hb h.2 β).trans hβ).trans hχ.2.symm)
      refine Algebra.TensorProduct.ext' fun c d => ?_
      rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.productMap_apply_tmul]
      rw [show α (chartRes ha h.1 c) = χ (c ⊗ₜ 1) from AlgHom.congr_fun h₁ c,
        show β (chartRes hb h.2 d) = χ (1 ⊗ₜ d) from AlgHom.congr_fun h₂ d, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have h0 : ψ (Algebra.TensorProduct.map (chartRes ha h.1) (chartRes hb h.2) (x W) - x V) = 0 :=
      hx W V h A ψ (by
        rw [Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right, hα, hβ]
        exact hrel)
    rw [map_sub, sub_eq_zero] at h0
    rw [← h0, ← hχ']
    rfl
  rw [key U ⟨Finset.subset_union_left, Finset.subset_union_left⟩ φ hφ,
    key U' ⟨Finset.subset_union_right, Finset.subset_union_right⟩ φ' hφ']

/-- The one-chart open of a word. -/
def wordOpen (n : ℕ) (w : ℕ → Fin 2) : ChartSet n :=
  ⟨{fun k : Fin n => w k}, Finset.singleton_nonempty _⟩

theorem chartFrames_wordOpen (hn : n ≤ N) (w : ℕ → Fin 2) :
    chartFrames hn (wordOpen n w) = {stackFrame w hn} := by
  rw [chartFrames, wordOpen, Finset.image_singleton, wordFrame]
  congr 1
  exact funext fun i => stack_congr _ fun l hl => dif_pos (hl.trans_le (Fin.is_le i))

/-- A chain framed by a word gives a point of its open. -/
theorem exists_hasChains_wordOpen {hn : n ≤ N} {A : Type} [CommRing A] [Algebra ℂ A]
    (L : Chain A N n) (w : ℕ → Fin 2) (hw : L.IsFramedBy (stackFrame w hn)) :
    ∃ φ : chartOverlap hn (wordOpen n w) ⊗[ℂ] chartOverlap hn (wordOpen n w) →ₐ[ℂ] A,
      HasChains (wordOpen n w, wordOpen n w) φ L L := by
  obtain ⟨α, hα, -⟩ := (isUniversalFor_chartChain hn (wordOpen n w)).2 A L fun s hs => by
    rw [chartFrames_wordOpen, Finset.mem_singleton] at hs
    exact hs ▸ hw
  exact ⟨Algebra.TensorProduct.productMap α α,
    (Algebra.TensorProduct.productMap_left α α).symm ▸ hα,
    (Algebra.TensorProduct.productMap_right α α).symm ▸ hα⟩

/-- A family has one value at a pair of equal chains of the locus. -/
theorem exists_value {hn : n ≤ N} {Rel : ChainRelation N n N n}
    {x : ∀ U : ChartSet n × ChartSet n, chartOverlap hn U.1 ⊗[ℂ] chartOverlap hn U.2}
    (hx : IsCompatibleFamily hn hn Rel x) {A : Type} [CommRing A] [Algebra ℂ A] (L : Chain A N n)
    (w : ℕ → Fin 2) (hw : L.IsFramedBy (stackFrame w hn)) (hL : Rel A L L) :
    ∃ c : A, ∀ (U : ChartSet n × ChartSet n)
      (φ : chartOverlap hn U.1 ⊗[ℂ] chartOverlap hn U.2 →ₐ[ℂ] A),
        HasChains U φ L L → φ (x U) = c := by
  obtain ⟨φ, hφ⟩ := exists_hasChains_wordOpen L w hw
  exact ⟨_, fun U ψ hψ => value_eq_of_compatible hx hψ hφ hL⟩

/-- **The chart by chart function of a compatible family on a locus of equal chains.** -/
theorem exists_chartFun {hn : n ≤ N} {Rel : ChainRelation N n N n}
    (Q : ∀ (A : Type) [CommRing A], Chain A N n → Prop)
    (hQ : ∀ (A : Type) [CommRing A] (L : Chain A N n), Q A L → Rel A L L)
    {x : ∀ U : ChartSet n × ChartSet n, chartOverlap hn U.1 ⊗[ℂ] chartOverlap hn U.2}
    (hx : IsCompatibleFamily hn hn Rel x) :
    ∃ F : Chain.ChartFun hn Q, F.IsCompatible ∧
      ∀ (U : ChartSet n × ChartSet n) (A : Type) [CommRing A] [Algebra ℂ A]
        (φ : chartOverlap hn U.1 ⊗[ℂ] chartOverlap hn U.2 →ₐ[ℂ] A) (L : Chain A N n)
        (_ : HasChains U φ L L) (w : ℕ → Fin 2) (hw : L.IsFramedBy (stackFrame w hn))
        (hL : Q A L), φ (x U) = F A L w hw hL := by
  choose F hF using fun (A : Type) (i : CommRing A) (j : Algebra ℂ A) (L : Chain A N n)
    (w : ℕ → Fin 2) (hw : L.IsFramedBy (stackFrame w hn)) (hL : Q A L) =>
      exists_value hx L w hw (hQ A L hL)
  refine ⟨fun A [i : CommRing A] [j : Algebra ℂ A] L w hw hL => F A i j L w hw hL, ⟨?_, ?_⟩, ?_⟩
  · intro A B i₁ j₁ i₂ j₂ f L w hw hL hL'
    obtain ⟨φ, hφ⟩ := exists_hasChains_wordOpen L w hw
    have h₁ := hF A i₁ j₁ L w hw hL (wordOpen n w, wordOpen n w) φ hφ
    have h₂ := hF B i₂ j₂ (L.map f.toRingHom) w (hw.map f.toRingHom) hL'
      (wordOpen n w, wordOpen n w) (f.comp φ) (hφ.comp f)
    exact h₂.symm.trans (congrArg f h₁)
  · intro A i₁ j₁ L w w' hw hw' hL
    obtain ⟨φ, hφ⟩ := exists_hasChains_wordOpen L w hw
    exact (hF A i₁ j₁ L w hw hL (wordOpen n w, wordOpen n w) φ hφ).symm.trans
      (hF A i₁ j₁ L w' hw' hL (wordOpen n w, wordOpen n w) φ hφ)
  · intro U A _ _ ψ L hψ w hw hL
    exact hF A _ _ L w hw hL U ψ hψ

/-- Such a family is a constant modulo the ideals if its function is constant. -/
theorem sub_algebraMap_mem_locusIdeal {hn : n ≤ N} {Rel : ChainRelation N n N n}
    {Q : ∀ (A : Type) [CommRing A], Chain A N n → Prop}
    (hRel : ∀ (A : Type) [CommRing A] (K L : Chain A N n), Rel A K L → K = L ∧ Q A L)
    (hQmap : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B) (L : Chain A N n),
      Q A L → Q B (L.map f))
    {x : ∀ U : ChartSet n × ChartSet n, chartOverlap hn U.1 ⊗[ℂ] chartOverlap hn U.2}
    {F : Chain.ChartFun hn Q}
    (hF : ∀ (U : ChartSet n × ChartSet n) (A : Type) [CommRing A] [Algebra ℂ A]
      (φ : chartOverlap hn U.1 ⊗[ℂ] chartOverlap hn U.2 →ₐ[ℂ] A) (L : Chain A N n)
      (_ : HasChains U φ L L) (w : ℕ → Fin 2) (hw : L.IsFramedBy (stackFrame w hn))
      (hL : Q A L), φ (x U) = F A L w hw hL)
    {c : ℂ} (hc : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N n) (w : ℕ → Fin 2)
      (hw : L.IsFramedBy (stackFrame w hn)) (hL : Q A L), F A L w hw hL = algebraMap ℂ A c)
    (U : ChartSet n × ChartSet n) :
    x U - c • 1 ∈ locusIdeal hn hn Rel U := by
  intro A _ _ φ hφ
  obtain ⟨he, hL⟩ := hRel A _ _ hφ
  rw [map_sub, sub_eq_zero, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
  refine Localization.eq_of_forall_exists_away fun q => ?_
  obtain ⟨g, hg, w, hw⟩ := exists_isFramedBy_stackFrame hn
    ((chartChain hn U.2).map (φ.comp Algebra.TensorProduct.includeRight).toRingHom) q
  refine ⟨g, hg, ?_⟩
  let e : A →ₐ[ℂ] Localization.Away g := IsScalarTower.toAlgHom ℂ A _
  rw [show algebraMap A (Localization.Away g) (φ (x U)) = e.comp φ (x U) from rfl,
    ← IsScalarTower.algebraMap_apply ℂ A (Localization.Away g)]
  refine (hF U _ (e.comp φ) _ ⟨?_, ?_⟩ w hw (hQmap _ _ (algebraMap A _) _ hL)).trans
    (hc _ _ w hw _)
  · rw [← he, map_map]
    rfl
  · rw [map_map]
    rfl

/-- **Functions on the diagonal are constants.** -/
theorem exists_sub_algebraMap_mem_diagonal {hn : n ≤ N}
    {x : ∀ U : ChartSet n × ChartSet n, chartOverlap hn U.1 ⊗[ℂ] chartOverlap hn U.2}
    (hx : IsCompatibleFamily hn hn (fun _ _ K L => K = L) x) :
    ∃ c : ℂ, ∀ U : ChartSet n × ChartSet n,
      x U - c • 1 ∈ locusIdeal hn hn (fun _ _ K L => K = L) U := by
  obtain ⟨F, hF, hval⟩ := exists_chartFun (fun _ _ _ => True) (fun _ _ _ _ => rfl) hx
  obtain ⟨c, hc, -⟩ := Chain.existsUnique_of_chartwise F hF
  exact ⟨c, sub_algebraMap_mem_locusIdeal (fun _ _ _ _ h => ⟨h, trivial⟩)
    (fun _ _ _ _ _ _ _ => trivial) hval fun A _ _ L w hw _ => hc A L w hw⟩

/-- **Functions on the part of the diagonal over the correspondence of a cap are constants.** -/
theorem exists_sub_algebraMap_mem_capDiagonal {j : ℕ} (hj : j ≤ n) {hN : n + 2 ≤ N}
    {x : ∀ U : ChartSet (n + 2) × ChartSet (n + 2), chartOverlap hN U.1 ⊗[ℂ] chartOverlap hN U.2}
    (hx : IsCompatibleFamily hN hN
      (fun A _ K L => K = L ∧ L.member (j + 2) = (L.member j).comap (shift A N)) x) :
    ∃ c : ℂ, ∀ U : ChartSet (n + 2) × ChartSet (n + 2), x U - c • 1 ∈ locusIdeal hN hN
      (fun A _ K L => K = L ∧ L.member (j + 2) = (L.member j).comap (shift A N)) U := by
  obtain ⟨F, hF, hval⟩ := exists_chartFun
    (fun A _ L => L.member (j + 2) = (L.member j).comap (shift A N))
    (fun _ _ _ h => ⟨rfl, h⟩) hx
  obtain ⟨c, hc, -⟩ := Chain.existsUnique_of_chartwise_cap hj hN F hF
  exact ⟨c, sub_algebraMap_mem_locusIdeal (fun _ _ _ _ h => h)
    (fun A B _ _ f L hL => member_map_eq_comap L hj hN hL f) hval hc⟩

end CautisKamnitzer
