/-
Webs of the B2 spider modulo those that are cut off from a clasp, and paths.
-/
import Canon.Lemmas.Skein.Spider.B2.Basis
import Canon.Lemmas.Skein.Spider.B2.Clasp
import Canon.Lemmas.Skein.Spider.B2.Encode
import Canon.Lemmas.WebCategory.WordPairing

/-!
# Paths that are highest on a clasp

Let `s` be a clasp between the ends `A` and `B`.  A path around `s` of too small a weight cuts off
a web whose state sum vanishes at all states that are highest on `s`, as webs keep the total weight.
So the webs modulo these are at least as many as the weight paths of `s ++ B ++ A` to zero that
begin with the highest labels of `s`.

* `AdditionalLemmas.B2Clasp.highest`: the highest labels.
* `AdditionalLemmas.B2Clasp.cutOff`: the webs that are cut off from a clasp.
* `AdditionalLemmas.B2Clasp.card_le_finrank_quotient`: the lower bound.
-/

open CategoryTheory MonoidalCategory FurtherNotions.B2Clasp PresentedBicategory Skein Skein.B2
  Skein.PlanarWebSignature

namespace AdditionalLemmas.B2Clasp

/-- If `A` has a dual on either side, an invariant of `A ⊗ X` is turned into one of `X ⊗ A`. -/
theorem exists_turn {K C : Type*} [CommRing K] [Category C] [Preadditive C] [Linear K C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] (A A' : C)
    [ExactPairing A A'] [ExactPairing A' A] :
    ∃ r : ∀ X : C, (𝟙_ C ⟶ A ⊗ X) ≃ₗ[K] (𝟙_ C ⟶ X ⊗ A),
      ∀ {X Y : C} (f : 𝟙_ C ⟶ A ⊗ X) (g : X ⟶ Y), r Y (f ≫ A ◁ g) = r X f ≫ g ▷ A := by
  let e (X : C) : (𝟙_ C ⟶ A ⊗ X) ≃ (𝟙_ C ⟶ X ⊗ A) :=
    (tensorLeftHomEquiv (𝟙_ C) A A' X).symm.trans
      (((ρ_ A' ≪≫ (λ_ A').symm).homCongr (Iso.refl X)).trans (tensorRightHomEquiv (𝟙_ C) A' A X))
  refine ⟨fun X => { e X with map_add' := fun f g => ?_, map_smul' := fun c f => ?_ }, ?_⟩
  · simp [e, tensorLeftHomEquiv, tensorRightHomEquiv, Iso.homCongr]
  · simp [e, tensorLeftHomEquiv, tensorRightHomEquiv, Iso.homCongr]
  · intro X Y f g
    have h : (tensorLeftHomEquiv (𝟙_ C) A A' Y).symm (f ≫ A ◁ g) =
        (tensorLeftHomEquiv (𝟙_ C) A A' X).symm f ≫ g := by
      rw [Equiv.symm_apply_eq, tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply]
    change tensorRightHomEquiv (𝟙_ C) A' A Y (_ ≫ (_ ≫ _)) = tensorRightHomEquiv _ _ _ _ _ ≫ _
    rw [← tensorRightHomEquiv_naturality, h]
    simp

/-- The highest label of a strand. -/
def highest : Strand → Label
  | .single => 0
  | .double => 4

/-- The weight of a word exceeds that of its states by a sum of simple roots. -/
theorem exists_weight_eq_wsum_add (a : List Label) : ∃ m n : ℕ,
    (weight (strands a) 0 : ℤ) = (wsum a).1 + 2 * m - 2 * n ∧
      (weight (strands a) 1 : ℤ) = (wsum a).2 - m + 2 * n := by
  induction a with
  | nil => exact ⟨0, 0, by simp [weight, wsum], by simp [weight, wsum]⟩
  | cons l a ih =>
    obtain ⟨m, n, h0, h1⟩ := ih
    have key : ∀ l : Label, ∃ m n : Fin 3,
        (weight [strandOf l] 0 : ℤ) = (wt l).1 + 2 * m.val - 2 * n.val ∧
          (weight [strandOf l] 1 : ℤ) = (wt l).2 - m.val + 2 * n.val := by decide
    obtain ⟨m', n', h0', h1'⟩ := key l
    have hw : wsum (l :: a) = wt l + wsum a := by simp [wsum]
    have hs : ∀ i, weight (strands (l :: a)) i = weight [strandOf l] i + weight (strands a) i :=
      weight_cons _ _
    refine ⟨m + m', n + n', ?_, ?_⟩ <;> rw [hw, hs] <;> push_cast
    · rw [Prod.fst_add]
      omega
    · rw [Prod.snd_add]
      omega

/-- The highest state of a word has the weight of the word. -/
theorem wsum_highest (s : List Strand) :
    wsum (s.map highest) = ((weight s 0 : ℤ), (weight s 1 : ℤ)) := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have h : wsum ((c :: s).map highest) = wt (highest c) + wsum (s.map highest) := by simp [wsum]
    rw [h, ih, weight_cons c s 0, weight_cons c s 1, Nat.cast_add, Nat.cast_add]
    cases c <;> rfl

/-- The pieces keep the total weight of a state. -/
theorem wsum_of_mem_pieceList (p : signature.Piece) {t : List Label}
    (ht : List.Forall₂ Allowed (Piece.dom (S := signature) p) t) :
    ∀ r ∈ pieceList p t, wsum r.2 = wsum t := by
  have h : ∀ p ∈ allPieces, ∀ t ∈ stateList (Piece.dom (S := signature) p),
      ∀ r ∈ pieceList p t, wsum r.2 = wsum t := by decide +kernel
  exact h p (mem_allPieces p) t (mem_stateList ht)

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- The combinations of states of a word with a given total weight. -/
def statesOf (x : List Strand) (v : ℤ × ℤ) : Submodule K (List Label →₀ K) :=
  Finsupp.supported K K {s | s ∈ (model q).states x ∧ wsum s = v}

/-- The pieces keep the total weight. -/
theorem loc_mem_statesOf (p : signature.Piece) {t : List Label}
    (ht : t ∈ (model q).states (Piece.dom (S := signature) p)) :
    (model q).loc p t ∈ statesOf q (Piece.cod (S := signature) p) (wsum t) := by
  have h1 := wsum_of_mem_pieceList p ht
  have h2 := pieceList_forall₂ p ht
  change StateSum.toFinsupp ((pieceList p t).map fun r => (Mono.eval q r.1, r.2)) ∈ _
  generalize pieceList p t = l at h1 h2
  induction l with
  | nil => simp [StateSum.toFinsupp]
  | cons r l ih =>
    simp only [List.map_cons, StateSum.toFinsupp, List.sum_cons] at ih ⊢
    exact add_mem (Finsupp.single_mem_supported K _ ⟨h2 r List.mem_cons_self,
      h1 r List.mem_cons_self⟩) (ih (fun r hr => h1 r (List.mem_cons_of_mem _ hr))
        fun r hr => h2 r (List.mem_cons_of_mem _ hr))

/-- Webs keep the total weight. -/
theorem stateOp_mem_statesOf {x y : List Strand} {v : ℤ × ℤ} {m : signature.Diagram K}
    (hm : m ∈ webSpan K (S := signature) x y) {w : List Label →₀ K} (hw : w ∈ statesOf q x v) :
    stateOp (model q).loc m w ∈ statesOf q y v := by
  induction hm using Submodule.span_induction generalizing w with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x w with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simpa using hw
    | cons l d ih =>
      obtain ⟨-, -, rfl, h4⟩ := isDiag_cons_iff.1 hd
      rw [List.map_cons, List.prod_cons, stateOp_mul, LinearMap.comp_apply]
      refine ih (map_mem_of_forall_single _ (fun s hs => ?_) hw) h4
      obtain ⟨pre, t, post, rfl, h₁, h₂, h₃⟩ := (model q).exists_context hs.1
      rw [stateOp_ι, (model q).labelOp_apply l.2.1 h₁ h₃]
      refine map_mem_of_forall_single (embed K pre post) (fun t' ht' => ?_)
        (loc_mem_statesOf q _ h₂)
      rw [embed_single]
      refine Finsupp.single_mem_supported K 1 ⟨(model q).context_mem h₁ ht'.1 h₃, ?_⟩
      rw [← hs.2]
      simp [ht'.2]
  | zero => simp
  | add m n _ _ ihm ihn =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ihm hw) (ihn hw)
  | smul c m _ ihm =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (ihm hw)

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The coordinates of a combination of webs from the empty word. -/
theorem webCoord_homMk {x : List Strand} {m : signature.Diagram K}
    (hm : m ∈ webSpan K (S := signature) [] x) :
    webCoord q x (PlanarWebCategory.homMk (s := (⟨[]⟩ : Spider q)) (t := ⟨x⟩) m hm) =
      stateOp (model q).loc m (Finsupp.single [] 1) :=
  wordCoord_map q (X := ⟨[]⟩) (Y := ⟨x⟩) hm (1 : K)

/-- A web that a path of too small a weight cuts off from the clasp `s` vanishes at the states that
are highest on `s`. -/
theorem webCoord_comp_whiskerRight {s t A B : List Strand} (h : ¬ WeightLE (weight s) (weight t))
    (y : 𝟙_ (Spider q) ⟶ (ofWord q t ⊗ ofWord q B) ⊗ ofWord q A) (z : ofWord q t ⟶ ofWord q s)
    (ρ : List Label) :
    webCoord q (s ++ B ++ A) (y ≫ (z ▷ ofWord q B) ▷ ofWord q A) (s.map highest ++ ρ) = 0 := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk y
  obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk z
  have hn' : whisk K [] A (whisk K [] B n) ∈
      webSpan K (S := signature) (t ++ B ++ A) (s ++ B ++ A) :=
    whisk_mem_cells (a := ()) [] A (whisk_mem_cells (a := ()) [] B hn)
  refine (DFunLike.congr_fun (webCoord_homMk q (m := m * whisk K [] A (whisk K [] B n))
    (mul_mem_cells hm hn')) _).trans ?_
  rw [stateOp_mul, LinearMap.comp_apply]
  refine (Finsupp.mem_supported' K (s := {o | ∀ ρ, o ≠ s.map highest ++ ρ}) _).1
    (map_mem_of_forall_single _ (fun σ hσ => ?_)
      ((model q).stateOp_mem hm (Finsupp.single_mem_supported K 1 List.Forall₂.nil))) _
    fun h => h ρ rfl
  obtain ⟨ab, c, rfl, hab, hc⟩ := forall₂_append_left hσ
  obtain ⟨a, b, rfl, ha, hb⟩ := forall₂_append_left hab
  have e {R : List Strand} {b : List Label} (hb : b ∈ (model q).states R) (n : signature.Diagram K)
      (w : List Label →₀ K) : stateOp (model q).loc (whisk K [] R n) (embed K [] b w) =
        embed K [] b (stateOp (model q).loc n w) :=
    LinearMap.congr_fun (stateOp_whisk_comp_embed (model q).loc [] R (pre := []) rfl
      ((model q).length_eq hb) n) w
  have e' := e hc (whisk K [] B n) (embed K [] b (Finsupp.single a 1))
  rw [e hb, embed_embed, embed_embed, embed_single, List.nil_append, List.nil_append,
    ← List.append_assoc] at e'
  rw [e']
  refine map_mem_of_forall_single (embed K [] (b ++ c)) (fun o ho => ?_)
    (stateOp_mem_statesOf q hn (Finsupp.single_mem_supported K 1 ⟨ha, rfl⟩))
  rw [embed_single, List.nil_append]
  refine Finsupp.single_mem_supported K 1 fun ρ' h' => h ?_
  obtain ⟨rfl, -⟩ := List.append_inj h' (by simpa using (model q).length_eq ho.1)
  obtain ⟨i, j, h0, h1⟩ := exists_weight_eq_wsum_add a
  rw [forall₂_allowed_iff.1 ha, ← ho.2, wsum_highest] at h0 h1
  exact ⟨i, j, h0, h1⟩

/-- The webs with the ends `A`, `s` and `B` that a path of too small a weight cuts off from the
clasp `s`. -/
def cutOff {K : Type*} [CommRing K] (q : Kˣ) (A s B : List Strand) :
    Submodule K (𝟙_ (Spider q) ⟶ ofWord q A ⊗ ofWord q s ⊗ ofWord q B) :=
  Submodule.span K {x | ∃ (t : List Strand)
    (y : 𝟙_ (Spider q) ⟶ ofWord q A ⊗ ofWord q t ⊗ ofWord q B) (z : ofWord q t ⟶ ofWord q s),
      ¬ WeightLE (weight s) (weight t) ∧ x = y ≫ ofWord q A ◁ (z ▷ ofWord q B)}

variable {A s B : List Strand}

/-- The web spaces are finite-dimensional. -/
theorem finite_hom (x : List Strand) : Module.Finite K ((⟨[]⟩ : Spider q) ⟶ ⟨x⟩) :=
  Module.Finite.of_injective ((interpretationFunctor q).mapLinearMap K)
    (basis_of_code (exists_code_nonElliptic x)).2.2.injective

/-- The webs modulo those that are cut off from the clasp `s` are at least as many as the paths of
the word, read from `s` on, that are highest on `s`. -/
theorem card_le_finrank_quotient (P : Finset (List Label))
    (hP : ∀ π ∈ P, Fits 0 π 0 ∧ strands π = s ++ B ++ A ∧ s.map highest <+: π) :
    P.card ≤ Module.finrank K (_ ⧸ cutOff q A s B) := by
  obtain ⟨⟨p'⟩, ⟨p⟩⟩ := PlanarWebCategory.nonempty_exactPairing (relations q) A
  obtain ⟨r, hr⟩ := exists_turn (K := K) (ofWord q A) ⟨(A.map signature.dual).reverse⟩
  have := finite_hom q (A ++ (s ++ B))
  let coords : (𝟙_ (Spider q) ⟶ (ofWord q s ⊗ ofWord q B) ⊗ ofWord q A) →ₗ[K] (P → K) :=
    LinearMap.pi fun π => Finsupp.lapply π.1 ∘ₗ webCoord q (s ++ B ++ A)
  have hker : cutOff q A s B ≤ LinearMap.ker (coords ∘ₗ (r _).toLinearMap) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨t, y, z, hst, rfl⟩
    refine funext fun π => ?_
    obtain ⟨ρ, hρ⟩ := (hP _ π.2).2.2
    change webCoord q (s ++ B ++ A) (r _ (y ≫ ofWord q A ◁ (z ▷ ofWord q B))) π.1 = 0
    rw [hr, ← hρ]
    exact webCoord_comp_whiskerRight q hst _ z ρ
  obtain ⟨f, hf⟩ := exists_linearIndependent q P fun π hπ => ⟨(hP π hπ).1, (hP π hπ).2.1⟩
  choose g hg using fun π => (range_webCoord q (s ++ B ++ A)).ge (f π).2
  have key : LinearIndependent K fun π => (cutOff q A s B).mkQ ((r _).symm (g π)) := by
    refine LinearIndependent.of_comp ((cutOff q A s B).liftQ _ hker) (Eq.mp ?_ hf)
    congr 1
    funext π τ
    change _ = webCoord q (s ++ B ++ A) (r _ ((r _).symm (g π))) τ.1
    rw [LinearEquiv.apply_symm_apply, hg]
  have : Module.Finite K (_ ⧸ cutOff q A s B) := inferInstance
  simpa using key.fintype_card_le_finrank

end

end AdditionalLemmas.B2Clasp
