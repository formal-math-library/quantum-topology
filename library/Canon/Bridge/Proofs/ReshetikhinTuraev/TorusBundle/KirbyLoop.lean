/-
A closed loop of the Kirby colour round one strand, twice in opposite senses.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.LineSplit
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertModel.HandleValue

/-!
# A Kirby loop round a strand in a closed word

A loop of the Kirby colour that goes one way round a strand between two parts of a closed word
and the other way round it between the same parts in the other order cuts the strand: the trace
becomes that of the product of the two parts with the strand closed up, at the cost of the
dimension of the category over that of the colour.  When one part is a single clasp of the strand
with its neighbour, what remains is the value of that clasp and the trace of the other part.

## Main definitions

* `Canon.BraidLine.claspValue`: the closed trace of two strands clasped.

## Main results

* `Canon.claspValue_true`, `Canon.claspValue_false`: the two clasps are the two S-matrices.
* `Canon.sum_qdim_mul_lineTrace_loop`: the cut in a closed word.
* `Canon.sum_qdim_mul_lineTrace_loop_clasp`: the cut next to a clasp.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

open BraidLine StateSum

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

variable (k) in
/-- The closed trace of two strands clasped. -/
def BraidLine.claspValue [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [RibbonCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteSemisimpleSpherical k C] {α : Type*} (f : α → C) (b : Bool) (x y : α) : k :=
  lineTrace k f [x, y] [(0, b), (0, b)]

variable [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [IsFiniteSemisimpleSpherical k C]

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- The positive clasp of two simple colours is the entry of the S-matrix. -/
theorem claspValue_true (x y : SimpleClass C) :
    claspValue k SimpleClass.rep true x y = sMatrix k C x y :=
  lineTrace_clasp _ x y

omit [IsModularCategory k C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- The trace of a conjugate endomorphism. -/
theorem traceScalar_conj_iso {U V : C} (i : U ≅ V) (g : V ⟶ V) :
    traceScalar k U (i.hom ≫ g ≫ i.inv) = traceScalar k V g := by
  rw [traceScalar_comp_comm, Category.assoc, i.inv_hom_id, Category.comp_id]

/-- The negative clasp of two simple colours is the entry of the S-matrix with a dual. -/
theorem claspValue_false [IsAlgClosed k] (x y : SimpleClass C) :
    claspValue k SimpleClass.rep false x y = sMatrixDual k C x y := by
  have := GrothendieckRing.simple_rightDual k x.rep
  have hε : ε_ x.rep (x.repᘁ : C) ≠ 0 := fun h0 => id_nonzero x.rep <| by
    have h := ExactPairing.evaluation_coevaluation x.rep (x.repᘁ : C)
    rw [h0] at h
    simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero] at h
    rw [← cancel_epi (λ_ x.rep).hom, ← cancel_mono (ρ_ x.rep).inv]
    simpa using h.symm
  have : HasScalarEnd_o k x.rep := inferInstance
  set c := endScalar k (rightPartialTrace y.rep ((β_ y.rep x.rep).inv ≫ (β_ x.rep y.rep).inv))
  have hc : rightPartialTrace y.rep ((β_ y.rep x.rep).inv ≫ (β_ x.rep y.rep).inv) = c • 𝟙 x.rep :=
    (endScalar_smul_id _).symm
  have h := rightPartialTrace_inv_monodromy_comp y.rep (ε_ x.rep (x.repᘁ : C))
  rw [hc, rightPartialTrace_monodromy k, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, whiskerLeft_id, id_whiskerRight, Linear.smul_comp,
    Linear.smul_comp, Category.id_comp] at h
  rw [claspValue, lineTrace_eq_traceScalar_lineEnd _ (top_pair x y false), lineEnd_pair]
  refine (traceScalar_conj_iso _ _).trans ?_
  show endScalar k (catTrace ((β_ y.rep x.rep).inv ≫ (β_ x.rep y.rep).inv)) = _
  rw [catTrace_tensor_eq, hc, catTrace_eq_smul_qdim, smul_left_injective k hε h]
  show _ = hopfLinkScalar k (x.repᘁ : C) y.rep
  rw [hopfLinkScalar_eq_loopScalar_mul, qdim_rightDual]

/-- Closing one of two clasped strands leaves the scalar of the clasp over the dimension of the
other. -/
theorem rightPartialTrace_overUnder_sq (b : Bool) (a s : SimpleClass C)
    (hd : qdim k a.rep ≠ 0) :
    rightPartialTrace s.rep (overUnder a.rep s.rep b ≫ overUnder s.rep a.rep b) =
      (claspValue k SimpleClass.rep b a s / qdim k a.rep) • 𝟙 a.rep := by
  set M := overUnder a.rep s.rep b ≫ overUnder s.rep a.rep b with hM
  have hc : rightPartialTrace s.rep M = endScalar k (rightPartialTrace s.rep M) • 𝟙 a.rep :=
    (endScalar_smul_id _).symm
  have hv : claspValue k SimpleClass.rep b a s =
      endScalar k (rightPartialTrace s.rep M) * qdim k a.rep := by
    rw [claspValue, lineTrace_eq_traceScalar_lineEnd _ (top_pair a s b), lineEnd_pair]
    refine (traceScalar_conj_iso _ _).trans ?_
    rw [traceScalar_apply, catTrace_tensor_eq]
    conv_lhs => rw [← hM, hc, catTrace_smul, endScalar_smul, catTrace_id]
    rfl
  rw [hv, mul_div_assoc, div_self hd, mul_one, ← hc]

/-- **The cut under the trace.** -/
theorem sum_qdim_mul_traceScalar_conjMonodromy [Fintype (SimpleClass C)] (s : SimpleClass C)
    {W : C} (G Q : W ⊗ s.rep ⟶ W ⊗ s.rep) :
    ∑ t : SimpleClass C, qdim k t.rep * traceScalar k ((W ⊗ s.rep) ⊗ t.rep)
        (((α_ W s.rep t.rep).hom ≫ W ◁ ((β_ t.rep s.rep).inv ≫ (β_ s.rep t.rep).inv) ≫
          (α_ W s.rep t.rep).inv) ≫ G ▷ t.rep ≫
          ((α_ W s.rep t.rep).hom ≫ W ◁ ((β_ s.rep t.rep).hom ≫ (β_ t.rep s.rep).hom) ≫
            (α_ W s.rep t.rep).inv) ≫ Q ▷ t.rep) =
      sphericalDim k C / qdim k s.rep *
        traceScalar k W (rightPartialTrace s.rep G ≫ rightPartialTrace s.rep Q) := by
  classical
  have hten : ∀ {X Y : C} (F : X ⊗ Y ⟶ X ⊗ Y),
      traceScalar k (X ⊗ Y) F = traceScalar k X (rightPartialTrace Y F) := fun F => by
    rw [traceScalar_apply, traceScalar_apply, catTrace_tensor_eq]
  calc _ = traceScalar k (W ⊗ s.rep) ((∑ t : SimpleClass C, qdim k t.rep • rightPartialTrace t.rep
        ((α_ W s.rep t.rep).hom ≫ W ◁ ((β_ t.rep s.rep).inv ≫ (β_ s.rep t.rep).inv) ≫
          (α_ W s.rep t.rep).inv ≫ G ▷ t.rep ≫ (α_ W s.rep t.rep).hom ≫
          W ◁ ((β_ s.rep t.rep).hom ≫ (β_ t.rep s.rep).hom) ≫ (α_ W s.rep t.rep).inv)) ≫ Q) := by
        rw [Preadditive.sum_comp, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hten, Linear.smul_comp, map_smul, smul_eq_mul, ← rightPartialTrace_comp_whiskerRight]
        simp only [Category.assoc]
    _ = _ := by
        rw [sum_qdim_smul_rightPartialTrace_conjMonodromy, Linear.smul_comp, map_smul, smul_eq_mul,
          hten]
        congr 2
        simpa using rightPartialTrace_naturality (rightPartialTrace s.rep G) Q (𝟙 W)

/-- **A loop cuts a strand of a closed word.** -/
theorem sum_qdim_mul_lineTrace_loop [Fintype (SimpleClass C)] (l : List (SimpleClass C))
    (s : SimpleClass C) {u v : List (ℕ × Bool)} (hu : ∀ y ∈ u, y.1 < l.length)
    (hv : ∀ y ∈ v, y.1 < l.length) (hu' : top (l ++ [s]) u = l ++ [s])
    (hv' : top (l ++ [s]) v = l ++ [s]) :
    ∑ t : SimpleClass C, qdim k t.rep * lineTrace k SimpleClass.rep (l ++ [s] ++ [t])
        ([(l.length, false), (l.length, false)] ++ u ++ [(l.length, true), (l.length, true)] ++ v) =
      sphericalDim k C / qdim k s.rep * traceScalar k (tensorList SimpleClass.rep l)
        (rightPartialTrace s.rep ((snocIso SimpleClass.rep l s).inv ≫
            lineEnd SimpleClass.rep hu' ≫ (snocIso SimpleClass.rep l s).hom) ≫
          rightPartialTrace s.rep ((snocIso SimpleClass.rep l s).inv ≫
            lineEnd SimpleClass.rep hv' ≫ (snocIso SimpleClass.rep l s).hom)) := by
  rw [← sum_qdim_mul_traceScalar_conjMonodromy]
  refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
  set f : SimpleClass C → C := SimpleClass.rep
  have hb : ∀ b : Bool, top (l ++ [s] ++ [t]) [(l.length, b), (l.length, b)] = l ++ [s] ++ [t] :=
    fun b => SlicedTangle.swapAt_swapAt _ _
  have hext : ∀ {w : List (ℕ × Bool)}, (∀ y ∈ w, y.1 < l.length) →
      top (l ++ [s]) w = l ++ [s] → top (l ++ [s] ++ [t]) w = l ++ [s] ++ [t] := fun hw e => by
    rw [top_append_right _ _ _ fun y hy => by have := hw y hy; simp; omega, e]
  have h₁ : top (l ++ [s] ++ [t]) ([(l.length, false), (l.length, false)] ++ u) =
      l ++ [s] ++ [t] := by rw [top_append, hb, hext hu hu']
  have h₂ : top (l ++ [s] ++ [t]) ([(l.length, false), (l.length, false)] ++ u ++
      [(l.length, true), (l.length, true)]) = l ++ [s] ++ [t] := by rw [top_append, h₁, hb]
  have h₃ : top (l ++ [s] ++ [t]) ([(l.length, false), (l.length, false)] ++ u ++
      [(l.length, true), (l.length, true)] ++ v) = l ++ [s] ++ [t] := by
    rw [top_append, h₂, hext hv hv']
  rw [lineTrace_eq_traceScalar_lineEnd f h₃, lineEnd_append f h₂ (hext hv hv'),
    lineEnd_append f h₁ (hb true), lineEnd_append f (hb false) (hext hu hu')]
  set I := splitIso f l s [t] ≪≫ whiskerLeftIso (tensorList f l ⊗ f s) (ρ_ (f t))
  have conj : ∀ {A B : tensorList f (l ++ [s] ++ [t]) ⟶ tensorList f (l ++ [s] ++ [t])}
      {A' B' : (tensorList f l ⊗ f s) ⊗ f t ⟶ (tensorList f l ⊗ f s) ⊗ f t},
      A ≫ I.hom = I.hom ≫ A' → B ≫ I.hom = I.hom ≫ B' → (A ≫ B) ≫ I.hom = I.hom ≫ A' ≫ B' :=
    fun hA hB => by rw [Category.assoc, hB, reassoc_of% hA]
  have e := conj (conj (conj (lineEnd_last_clasp f l s t false (hb false))
    (lineEnd_before_last f l s t hu hu' (hext hu hu')))
      (lineEnd_last_clasp f l s t true (hb true)))
        (lineEnd_before_last f l s t hv hv' (hext hv hv'))
  have key : ∀ {U V : C} (i : U ≅ V) (a : U ⟶ U) (a' : V ⟶ V), a ≫ i.hom = i.hom ≫ a' →
      traceScalar k U a = traceScalar k V a' := fun i a a' h => by
    rw [← Category.comp_id a, ← i.hom_inv_id, ← Category.assoc, h, Category.assoc,
      traceScalar_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [key I _ _ e]
  simp only [Category.assoc]

/-- Closing the last strand of a line after a clasp with the strand before it. -/
theorem rightPartialTrace_lineEnd_clasp (L : List (SimpleClass C)) (a s : SimpleClass C)
    (b : Bool) (hd : qdim k a.rep ≠ 0)
    (h : top (L ++ [a] ++ [s]) [(L.length, b), (L.length, b)] = L ++ [a] ++ [s]) :
    rightPartialTrace s.rep ((snocIso SimpleClass.rep (L ++ [a]) s).inv ≫
        lineEnd SimpleClass.rep h ≫ (snocIso SimpleClass.rep (L ++ [a]) s).hom) =
      (claspValue k SimpleClass.rep b a s / qdim k a.rep) •
        𝟙 (tensorList SimpleClass.rep (L ++ [a])) := by
  set f : SimpleClass C → C := SimpleClass.rep
  set j := snocIso f L a
  set M := overUnder (f a) (f s) b ≫ overUnder (f s) (f a) b
  have hI : (splitIso f L a [s]).hom ≫ (tensorList f L ⊗ f a) ◁ (ρ_ (f s)).hom =
      (snocIso f (L ++ [a]) s).hom ≫ j.hom ▷ f s := by
    have key : ∀ {U P Q T T' : C} (A : U ⟶ P ⊗ T') (g : P ⟶ Q) (r : T' ⟶ T),
        (A ≫ g ▷ T') ≫ Q ◁ r = (A ≫ P ◁ r) ≫ g ▷ T := fun A g r => by
      rw [Category.assoc, Category.assoc, whisker_exchange]
    exact key _ _ _
  have e := lineEnd_last_clasp f L a s b h
  rw [hI] at e
  have hU : (snocIso f (L ++ [a]) s).inv ≫ lineEnd f h ≫ (snocIso f (L ++ [a]) s).hom =
      j.hom ▷ f s ≫ ((α_ _ _ _).hom ≫ tensorList f L ◁ M ≫ (α_ _ _ _).inv) ≫ j.inv ▷ f s := by
    rw [Iso.inv_comp_eq, ← cancel_mono (j.hom ▷ f s)]
    simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id] at e ⊢
    exact e
  rw [hU, rightPartialTrace_naturality, rightPartialTrace_whiskerLeft,
    rightPartialTrace_overUnder_sq b a s hd, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]

/-- **A loop next to a clasp:** the strand is cut, the clasp gives its value, and the rest of the
word is left. -/
theorem sum_qdim_mul_lineTrace_loop_clasp [Fintype (SimpleClass C)] (L : List (SimpleClass C))
    (a s : SimpleClass C) (b d : Bool) (hd : qdim k a.rep ≠ 0) {q : List (ℕ × Bool)}
    (hq : ∀ y ∈ q, y.1 < L.length + 1) (hq' : top (L ++ [a] ++ [s]) q = L ++ [a] ++ [s]) :
    ∑ t : SimpleClass C, qdim k t.rep * lineTrace k SimpleClass.rep (L ++ [a] ++ [s] ++ [t])
        ([(L.length + 1, !d), (L.length + 1, !d)] ++ [(L.length, b), (L.length, b)] ++
          [(L.length + 1, d), (L.length + 1, d)] ++ q) =
      sphericalDim k C / qdim k s.rep * (claspValue k SimpleClass.rep b a s / qdim k a.rep) *
        lineTrace k SimpleClass.rep (L ++ [a] ++ [s]) q := by
  set f : SimpleClass C → C := SimpleClass.rep
  have hlen : (L ++ [a]).length = L.length + 1 := by simp
  have hu : ∀ y ∈ [(L.length, b), (L.length, b)], y.1 < (L ++ [a]).length := by simp [hlen]
  have hu' : top (L ++ [a] ++ [s]) [(L.length, b), (L.length, b)] = L ++ [a] ++ [s] :=
    SlicedTangle.swapAt_swapAt _ _
  have hq₂ : ∀ y ∈ q, y.1 < (L ++ [a]).length := by simpa [hlen] using hq
  have hU := rightPartialTrace_lineEnd_clasp (k := k) L a s b hd hu'
  set c := claspValue k f b a s / qdim k a.rep
  have hV : traceScalar k _ (rightPartialTrace s.rep ((snocIso f (L ++ [a]) s).inv ≫
      lineEnd f hq' ≫ (snocIso f (L ++ [a]) s).hom)) = lineTrace k f (L ++ [a] ++ [s]) q := by
    rw [traceScalar_apply, ← catTrace_tensor_eq, ← traceScalar_apply, traceScalar_comp_comm,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, lineTrace_eq_traceScalar_lineEnd f hq']
  cases d
  · have h₁ := sum_qdim_mul_lineTrace_loop (k := k) (L ++ [a]) s hq₂ hu hq' hu'
    rw [hU, Linear.comp_smul, Category.comp_id, map_smul, smul_eq_mul, hV, hlen,
      ← mul_assoc] at h₁
    refine Eq.trans (Finset.sum_congr rfl fun t _ => congrArg _ ?_) h₁
    have htop : top (L ++ [a] ++ [s] ++ [t])
        (([(L.length + 1, true), (L.length + 1, true)] ++ [(L.length, b), (L.length, b)]) ++
          ([(L.length + 1, false), (L.length + 1, false)] ++ q)) = L ++ [a] ++ [s] ++ [t] := by
      have hsq : ∀ (i : ℕ) (c : Bool), top (L ++ [a] ++ [s] ++ [t]) [(i, c), (i, c)] =
          L ++ [a] ++ [s] ++ [t] := fun i c => SlicedTangle.swapAt_swapAt _ _
      simp only [top_append, hsq]
      rw [top_append_right _ _ _ fun y hy => by have := hq y hy; simp; omega, hq']
    have e : top (L ++ [a] ++ [s] ++ [t])
        ([(L.length + 1, true), (L.length + 1, true)] ++ [(L.length, b), (L.length, b)]) =
          L ++ [a] ++ [s] ++ [t] := by
      rw [top_append, show top (L ++ [a] ++ [s] ++ [t]) [(L.length + 1, true), (L.length + 1, true)]
        = _ from SlicedTangle.swapAt_swapAt _ _]
      exact SlicedTangle.swapAt_swapAt _ _
    simp only [Bool.not_false]
    rw [List.append_assoc _ _ q, lineTrace_rotate f htop, e]
    simp [f]
  · have h₁ := sum_qdim_mul_lineTrace_loop (k := k) (L ++ [a]) s hu hq₂ hu' hq'
    rw [hU, Linear.smul_comp, Category.id_comp, map_smul, smul_eq_mul, hV, hlen,
      ← mul_assoc] at h₁
    simp only [Bool.not_true]
    exact h₁

end Canon

end
