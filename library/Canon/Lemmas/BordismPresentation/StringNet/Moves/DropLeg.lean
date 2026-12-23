import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.EndWords
import Canon.Lemmas.BordismPresentation.StringNet.Value.Cut
import Canon.Lemmas.BordismPresentation.StringNet.Words.LinePairing

/-!
# A leg closed by a vertex with one leg

A value on the one leg seen from the other side closes a leg.  If the lower half of a disc holds a
value with one leg at the centre and the upper half a value on that leg alone, the value of the
disc is the first one with that leg closed.

## Main definitions and results

* `BordismPresentation.StringNets.dropLetter`: the closing morphism.
* `BordismPresentation.StringNets.hasValue_dropLeg`: the value of the disc.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A leg closed by a value on the leg seen from the other side. -/
def dropLetter (a : C × Bool) (k : 𝟙_ C ⟶ lineObj [opposite a]) : lineObj [a] ⟶ lineObj [] :=
  linePairing.bend [a] (by simp) k

/-- Closing a leg at its end, then turning, is turning, then closing it in the middle. -/
theorem turn_comp_dropLetter {U V L : List (C × Bool)} (a : C × Bool)
    (k : 𝟙_ C ⟶ lineObj [opposite a]) (h : L = (U ++ [a]) ++ V) (e : U ++ V = U ++ V)
    (l : L = U ++ ([a] ++ V)) (l' : U ++ V = U ++ ([] ++ V))
    (g : V ++ (U ++ [a]) = (V ++ U) ++ ([a] ++ [])) (g' : V ++ U = (V ++ U) ++ ([] ++ []))
    (f : 𝟙_ C ⟶ lineObj L) :
    linePairing.turn (U ++ [a]) V h rfl f ≫
        inWord (o := lineLetter) (V ++ U) [] g g' (dropLetter a k) =
      linePairing.turn U V e rfl
        (f ≫ inWord (o := lineLetter) U V l l' (dropLetter a k)) :=
  (LetterPairing.turn_comp_left linePairing_isCyclic h rfl e rfl l l' (List.nil_append V).symm
    g g' rfl (by simp) (by simp) f _).symm

/-- Turning no legs gives the value back. -/
theorem turn_nil_heq (V : List (C × Bool)) {L L' : List (C × Bool)} (h : L = [] ++ V)
    (h' : L' = V ++ []) (f : 𝟙_ C ⟶ lineObj L) : HEq (linePairing.turn [] V h h' f) f := by
  rw [LetterPairing.turn_nil]
  have e : L = L' := by simp [h, h']
  subst e
  simp

/-- Turning all legs gives the value back. -/
theorem turn_all_heq (U : List (C × Bool)) {L L' : List (C × Bool)} (h : L = U ++ [])
    (h' : L' = [] ++ U) (f : 𝟙_ C ⟶ lineObj L) : HEq (linePairing.turn U [] h h' f) f :=
  (turn_nil_heq U h' h _).symm.trans (heq_of_eq (linePairing_isCyclic U [] h h' f))

/-- Composition along one leg as closing it. -/
theorem legCalculus_glue_singleton (V : List (Leg C)) (x : Leg C) (a : 𝟙_ C ⟶ legsObj (V ++ [x]))
    (b : 𝟙_ C ⟶ legsObj (revFlip flipLeg [x] ++ [])) (k : 𝟙_ C ⟶ lineObj [opposite x.colour])
    (hk : HEq b k) :
    legCalculus.glue V [x] [] a b = a ≫ inWord (o := lineLetter) (V.map Leg.colour) []
      (Y := []) (by simp) (by simp) (dropLetter x.colour k) := by
  have key : ∀ {U' : List (C × Bool)} {z : C × Bool} {L M N : List (C × Bool)} (e₀ : L = U' ++ [z])
      (e₁ : M = oppositeLine [z] ++ []) (e₂ : U' ++ [] = N) (a : 𝟙_ C ⟶ lineObj L)
      (b : 𝟙_ C ⟶ lineObj M) (k : 𝟙_ C ⟶ lineObj [opposite z]) (_ : HEq b k)
      (l : L = U' ++ ([z] ++ [])) (l' : N = U' ++ ([] ++ [])),
      lineCalculus.cast e₂ (glueLines U' [z] [] (lineCalculus.cast e₀ a)
          (lineCalculus.cast e₁ b)) =
        a ≫ inWord (o := lineLetter) U' [] l l' (dropLetter z k) := by
    intro U' z L M N e₀ e₁ e₂ a b k hk l l'
    subst e₀ e₁ e₂
    obtain rfl : b = k := eq_of_heq hk
    exact glueLines_eq _ _ _ _ _ _ _ _
  exact key _ _ _ a b k hk _ _

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-- **A leg closed inside a disc.**  The lower half has a value with one leg at the centre and
the upper half the value `k` on that leg alone. -/
theorem hasValue_dropLeg (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (c : Leg C)
    (hc : c.point = ⟨1 / 2, 1 / 2⟩) {pre post : List (Leg C)}
    {f : 𝟙_ C ⟶ legsObj (pre ++ c :: post)} {k : 𝟙_ C ⟶ lineObj [opposite c.colour]}
    (h₁ : HasValue G.toGraphData h (unitSquare ∩ {z | z.im ≤ 1 / 2}) (pre ++ c :: post) f)
    (h₂ : HasValue G.toGraphData h (unitSquare ∩ {z | 1 / 2 ≤ z.im}) [flipLeg c] k)
    (hoff : ∀ x ∈ pre ++ post, x.point.im ≠ 1 / 2) :
    HasValue G.toGraphData h unitSquare (pre ++ post)
      (f ≫ inWord (o := lineLetter) (X := [c.colour]) (Y := []) (pre.map Leg.colour)
        (post.map Leg.colour) (by simp) (by simp) (dropLetter c.colour k)) := by
  have hlow : lowerSide Complex.I (1 / 2) = {z : ℂ | z.im ≤ 1 / 2} := by ext z; simp
  have hup : upperSide Complex.I (1 / 2) = {z : ℂ | 1 / 2 ≤ z.im} := by ext z; simp
  have hci : c.point ∈ interior unitSquare := by
    rw [interior_unitSquare]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [hc]
  rw [← hlow] at h₁
  rw [← hup] at h₂
  have hP := hasLegs_of_hasValue G hd h₁ (isPiece_unitSquare.inter_lowerSide _ _)
  have hnd : (pre ++ c :: post).Nodup := List.Nodup.of_map _ hP.nodup
  have hfr : ∀ z ∈ frontier unitSquare, h z ∈ G.support → (conj Complex.I * z).re ≠ 1 / 2 := by
    intro z hz hs hb
    have hz' : z ∈ frontier (unitSquare ∩ lowerSide Complex.I (1 / 2)) :=
      ⟨subset_closure ⟨isPiece_unitSquare.frontier_subset hz, hb.le⟩,
        fun hi => hz.2 (interior_mono inter_subset_left hi)⟩
    obtain ⟨x, hx, rfl⟩ := hP.exists_leg z hz' hs
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hoff x (List.mem_append_left _ hx) (by simpa using hb)
    · exact hz.2 hci
    · exact hoff x (List.mem_append_right _ hx) (by simpa using hb)
  obtain ⟨V, X, W, a₁, a₂, hcut, t₁, t₂, hv⟩ := exists_cut G hd isPiece_unitSquare
    Complex.I_ne_zero ⟨c.point, hci, by norm_num [hc]⟩ hfr
    (x₁ := ⟨_, f⟩) (x₂ := ⟨[flipLeg c], k⟩) h₁ h₂
  -- the upper value has one leg
  obtain ⟨U₂, V₂, b, e₂, e₂'⟩ := t₂
  have hb₂ : U₂ ++ V₂ = [flipLeg c] := (congrArg Sigma.fst e₂).symm
  have hXW : revFlip flipLeg X ++ W = [flipLeg c] ∧ HEq a₂ k := by
    rcases U₂ with _ | ⟨u, U₂⟩
    · obtain rfl : V₂ = [flipLeg c] := hb₂
      obtain rfl : k = b := eq_of_heq (Sigma.mk.injEq .. ▸ e₂).2
      obtain ⟨e, e'⟩ := Sigma.mk.injEq .. ▸ e₂'
      refine ⟨e, e'.trans ?_⟩
      rw [legCalculus_rot_eq]
      exact turn_nil_heq _ _ _ _
    · simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hb₂
      obtain ⟨rfl, rfl, rfl⟩ := hb₂
      obtain rfl : k = b := eq_of_heq (Sigma.mk.injEq .. ▸ e₂).2
      obtain ⟨e, e'⟩ := Sigma.mk.injEq .. ▸ e₂'
      refine ⟨e, e'.trans ?_⟩
      rw [legCalculus_rot_eq]
      exact turn_all_heq _ _ _ _
  obtain ⟨hXW, hk⟩ := hXW
  rcases X with _ | ⟨x, _ | ⟨y, X⟩⟩
  · obtain rfl : W = [flipLeg c] := by simpa using hXW
    exact absurd (show (conj Complex.I * (flipLeg c).point).re = 1 / 2 by norm_num [hc])
      (hcut.off_line _ (by simp))
  swap
  · have := congrArg List.length hXW
    simp [revFlip] at this
    omega
  obtain ⟨hx, rfl⟩ : flipLeg x = flipLeg c ∧ W = [] := by simpa using hXW
  obtain rfl : c = x := by
    have := congrArg flipLeg hx
    simp only [flipLeg, opposite, Bool.not_not] at this
    exact this.symm
  rw [legCalculus_glue_singleton V c a₁ a₂ k hk] at hv
  -- the lower value is turned so that the leg at the centre is last
  obtain ⟨U₁, V₁, f', e₁, e₁'⟩ := t₁
  have hb₁ : pre ++ c :: post = U₁ ++ V₁ := congrArg Sigma.fst e₁
  have hVe : V ++ [c] = V₁ ++ U₁ := congrArg Sigma.fst e₁'
  have hcpre : c ∉ pre := fun h =>
    (List.nodup_append.1 hnd).2.2 _ h c List.mem_cons_self rfl
  have hcpost : c ∉ post := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  rcases List.eq_nil_or_concat' U₁ with rfl | ⟨U₁, u, rfl⟩
  · obtain ⟨rfl, rfl⟩ : pre = V ∧ post = [] := by
      have e : pre ++ c :: post = V ++ c :: [] := by rw [hb₁, hVe]; simp
      obtain ⟨h1, -, h2⟩ := (List.append_cons_inj_of_notMem hcpre hcpost).1 e
      exact ⟨h1, h2⟩
    obtain rfl : [] ++ V₁ = pre ++ [c] := hb₁.symm
    obtain rfl : f = f' := eq_of_heq (Sigma.mk.injEq .. ▸ e₁).2
    obtain ⟨-, e'⟩ := Sigma.mk.injEq .. ▸ e₁'
    have ha : HEq a₁ f := e'.trans (by
      rw [legCalculus_rot_eq]
      exact turn_nil_heq _ _ _ _)
    obtain rfl : a₁ = f := eq_of_heq ha
    simpa using hv
  obtain ⟨rfl, hu⟩ : V = V₁ ++ U₁ ∧ c = u := by
    rw [← List.append_assoc] at hVe
    obtain ⟨h1, h2⟩ := List.append_inj' hVe rfl
    exact ⟨h1, (List.cons.inj h2).1⟩
  subst hu
  obtain ⟨rfl, rfl⟩ : pre = U₁ ∧ post = V₁ := by
    have e : pre ++ c :: post = U₁ ++ c :: V₁ := by rw [hb₁]; simp
    obtain ⟨h1, -, h2⟩ := (List.append_cons_inj_of_notMem hcpre hcpost).1 e
    exact ⟨h1, h2⟩
  obtain ⟨-, e'⟩ := Sigma.mk.injEq .. ▸ e₁'
  have hf : HEq f' f := ((Sigma.mk.injEq .. ▸ e₁).2).symm
  have ha : a₁ = linePairing.turn (pre.map Leg.colour ++ [c.colour]) (post.map Leg.colour)
      (by simp) rfl f ≫ castLine (by simp) := by
    refine eq_of_heq (e'.trans ((heq_of_eq (legCalculus_rot_eq _ _ f')).trans ?_))
    refine HEq.trans ?_ (comp_eqToHom_heq _ _).symm
    congr 1 <;> simp
  rw [ha] at hv
  have hv' := hasValue_rot post pre (hasValue_cast (List.append_nil _) hv)
  refine (congrArg (fun z => HasValue G.toGraphData h unitSquare (pre ++ post) z) ?_).mp hv'
  have key : ∀ {U V W L L₂ L₃ L₄ L₅ : List (C × Bool)} (_ : W = V ++ U)
      (h₁ : L = (U ++ [c.colour]) ++ V) (e₁ : V ++ (U ++ [c.colour]) = L₂)
      (h₂ : L₂ = W ++ ([c.colour] ++ [])) (h₂' : L₃ = W ++ ([] ++ [])) (e₃ : L₃ = L₅)
      (h₃ : L₅ = V ++ U) (h₄ : L₄ = U ++ V)
      (l : L = U ++ ([c.colour] ++ V)) (l' : L₄ = U ++ ([] ++ V)) (f : 𝟙_ C ⟶ lineObj L),
      linePairing.turn V U h₃ h₄ (((linePairing.turn (U ++ [c.colour]) V h₁ rfl f ≫ castLine e₁) ≫
          inWord (o := lineLetter) W [] h₂ h₂' (dropLetter c.colour k)) ≫ castLine e₃) =
        f ≫ inWord (o := lineLetter) U V l l' (dropLetter c.colour k) := by
    intro U V W L L₂ L₃ L₄ L₅ hW h₁ e₁ h₂ h₂' e₃ h₃ h₄ l l' f
    subst hW h₄
    subst h₃
    subst e₃
    subst e₁
    simp only [castLine, eqToHom_refl]
    erw [Category.comp_id, Category.comp_id,
      turn_comp_dropLetter c.colour k h₁ rfl l rfl h₂ h₂' f]
    exact linePairing_isCyclic U V rfl rfl _
  refine (legCalculus_rot_eq post pre _).trans ?_
  refine (congrArg (linePairing.turn _ _ _ _) (legCalculus_cast _ _)).trans ?_
  exact key (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) f

end BordismPresentation.StringNets
