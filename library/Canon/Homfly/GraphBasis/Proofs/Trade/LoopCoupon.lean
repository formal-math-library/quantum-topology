/-
A sum of loops traded for one loop with a coupon.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.Substitution
import Canon.Homfly.GraphBasis.Proofs.Trade.WordSlide
import Canon.Lyubashenko.Proofs.Bichrome.RedLoops
import Canon.Lyubashenko.Proofs.Bichrome.RowMinima

/-!
# A sum of loops as one loop with a coupon

A loop runs straight through the standard cube to the left of another strand.  If the colours
`U i` are retracts of `G`, the combination with weights `w` of the values with the loop coloured
by the `U i` is the value with the loop coloured `G` and the combination of the idempotents on it
in the cube.

## Main results

* `SkeinStructure.GraphBasis.value_coupon_eq_sum`
-/

open CategoryTheory MonoidalCategory
open Canon Canon.RibbonValue Canon.SlicedTangle TensorCat Lyubashenko.Contraction
open Lyubashenko.Bichrome
open Canon.Skein Canon.Skein.RibbonLevel
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.GraphBasis

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A closed diagram has the value of the family `𝟙` pulled back along its slices. -/
theorem diagramValue_eq_pullW (D : ClosedRibbonGraphDiagram C) :
    diagramValue k D =
      Canon.endScalar k (X := 𝟙_ C) (pullW D.slices (single [] (𝟙 (𝟙_ C))) []) := by
  refine congrArg (Canon.endScalar k) ?_
  rw [pullW_of_isPath D.isPath]
  exact ((congrArg (fun q => D.eval _root_.id boxMap ≫ q) (single_self [] (𝟙 (𝟙_ C)))).trans
    (Category.comp_id _)).symm

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasScalarEnd_o k (𝟙_ C)] in
/-- A coupon alone evaluates to its colour. -/
theorem eval_coupon {s t : List (TangleEnd C)} (f : Box C s t) :
    (SlicedTangle.couponDiagram f).eval _root_.id (fun _ _ g => g) = f :=
  (evalPath_heq_eq _root_.id boxMap
    (show (SlicedTangle.couponDiagram f).slices = [(⟨[], .coupon f, []⟩ : Sl C)] by
      simp [ofGenerator]) (SlicedTangle.couponDiagram f).isPath).trans (evalPath_coupon f _)

/-- **Loops of retracts of `G` are one loop of colour `G` with a coupon.** -/
theorem value_coupon_eq_sum (hj : IsRightDualCoend F j) [Infinite C] {ι : Type*} [Fintype ι]
    {G : C} {U : ι → C} (emb : ∀ i, U i ⟶ G) (proj : ∀ i, G ⟶ U i)
    (hep : ∀ i, emb i ≫ proj i = 𝟙 (U i)) (w : ι → k) {p : TangleEnd C}
    {f : Box C [(G, true), p] [(G, true), p]}
    (hf : f = ∑ i, w i • strandBox (proj i ≫ emb i) p)
    {R RX : ClosedGraph C} (K : SpatialFramedLink) (hK : K.numComponents = 1)
    (hdK : Disjoint K.toFramedLink.image R.1.image) {δ : ℝ} (hδ : 0 < δ) {x x' : Fin 2 → ℝ}
    (hout : (RibbonPicture.ofGraph (withLoops R K.toFramedLink (fun _ => G) hdK).1
        ).restrict closedBoxᶜ = (RibbonPicture.ofGraph RX.1).restrict closedBoxᶜ)
    (hin : ∀ X : C, IsDrawing ((RibbonPicture.ofGraph
        (withLoops R K.toFramedLink (fun _ => X) hdK).1).restrict closedBox)
      (SlicedTangle.id (Coupon := Box C) [(X, true), p]))
    (hrow : ∀ X : C,
      IsStraightRow (RibbonPicture.ofGraph (withLoops R K.toFramedLink (fun _ => X) hdK).1)
        [(X, true), p] x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph (withLoops R K.toFramedLink (fun _ => X) hdK).1)
        [(X, true), p] x' 1 (1 + δ))
    (hinX : IsDrawing ((RibbonPicture.ofGraph RX.1).restrict closedBox)
      (SlicedTangle.couponDiagram f))
    (hrowX : IsStraightRow (RibbonPicture.ofGraph RX.1) [(G, true), p] x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph RX.1) [(G, true), p] x' 1 (1 + δ)) :
    value k RX = ∑ i, w i * value k (withLoops R K.toFramedLink (fun _ => U i) hdK) := by
  classical
  obtain ⟨c, hc⟩ := (show ({G, p.1} ∪ (Set.range U ∪ Set.range R.1.strandColour) : Set C).Finite
    from Set.Finite.union (by simp) ((Set.finite_range _).union
      (Set.finite_range _))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range, not_or, not_exists] at hc
  obtain ⟨⟨hcG, hcp⟩, hcU, hcR⟩ := hc
  let red : C → Prop := fun Y => Y = c
  let T := withLoops R K.toFramedLink (fun _ => c) hdK
  let s : List (TangleEnd C) := [(c, true), p]
  have hσp : ∀ X, toColour c X p.1 = p.1 := fun X => toColour_of_ne X (Ne.symm hcp)
  have hs' : ∀ X, s.map (Prod.map (toColour c X) _root_.id) = [(X, true), p] := fun X => by
    simp [s, Prod.map, hσp X, toColour_self]
  -- the loop alone has the colour `c`
  let i₀ : Fin T.1.numLoops :=
    Fin.castAdd R.1.numLoops (⟨0, hK ▸ Nat.one_pos⟩ : Fin K.numComponents)
  have hi₀ : T.1.loopColour i₀ = c := Fin.append_left (fun _ => c) R.1.loopColour _
  have huniq : ∀ e, T.1.strandColour e = c → e = Sum.inl i₀ := by
    rintro (e | e) he
    · refine congrArg Sum.inl ?_
      revert he
      refine Fin.addCases (m := K.numComponents) (n := R.1.numLoops) (fun e => ?_) (fun e => ?_) e
      · exact fun _ => congrArg (Fin.castAdd R.1.numLoops) (Fin.ext (by have := e.isLt; omega))
      · show Fin.append _ _ (Fin.natAdd _ e) = c → _
        erw [Fin.append_right]
        exact fun he => absurd he (hcR (.inl e))
    · exfalso
      revert he
      show Sum.elim _ _ (finSumFinEquiv.symm e) = c → _
      rcases finSumFinEquiv.symm e with l | l
      · exact l.elim0
      · exact hcR (.inr l)
  have hcoup : ∀ m, ∀ z ∈ (T.1.label m).bottom ++ (T.1.label m).top, ¬ red z.1 := fun m z hz h => by
    obtain ⟨e, he⟩ := T.1.exists_edgeColour_eq m hz
    exact Sum.inl_ne_inr (huniq (.inr e) (he.trans h)).symm
  -- common surroundings of the bare place and a coupon in it
  obtain ⟨T', hout', hin', hlo, hhi⟩ := exists_graph_replace_in_cube T (hin c) hδ (hrow c).1
    (hrow c).2 (SlicedTangle.couponDiagram (𝟙 (lineObj s) : Box C s s))
  obtain ⟨b, a, hb, ha, hD⟩ := exists_common_surroundings ![T, T']
    ![SlicedTangle.id (Coupon := Box C) s, SlicedTangle.couponDiagram (𝟙 (lineObj s) : Box C s s)]
    (fun m n => by
      fin_cases m <;> fin_cases n <;> first | rfl | exact hout' | exact hout'.symm)
    (fun m => by fin_cases m <;> first | exact hin c | assumption)
    hδ (x := x) (x' := x') (Fin.forall_fin_two.2 ⟨hrow c, hlo, hhi⟩)
  set r := turnEnds s with hr
  obtain ⟨U₀, D₀, iso₀, draw₀, sl₀⟩ := hD 0
  obtain ⟨U₁, D₁, iso₁, draw₁, sl₁⟩ := hD 1
  have hslice : ∀ {u : List (TangleEnd C)} (q : Box C u u),
      (SlicedTangle.couponDiagram q).slices = [(⟨[], .coupon q, []⟩ : Sl C)] := fun q => by
    simp [ofGenerator]
  replace sl₀ : D₀.slices = b ++ a := by simpa [SlicedTangle.id] using sl₀
  replace sl₁ : D₁.slices = b ++ (⟨[], .coupon (𝟙 (lineObj s) : Box C s s), r⟩ :: a) := by
    refine sl₁.trans ?_
    simp [hslice, Slice.whisker]
  obtain ⟨eL, eE, hcol⟩ := iso₀.exists_strandEquiv
  have sba : IsSeparated red (b ++ a) := by
    rw [← sl₀, isSeparated_iff]
    refine fun z hz u v box hgen =>
      draw₀.forall_couponLabel (fun l => ∀ e ∈ l.bottom ++ l.top, ¬ red e.1) (fun m e he h => ?_)
        z hz box hgen
    obtain ⟨e', he'⟩ := U₀.1.exists_edgeColour_eq m he
    obtain ⟨e'', rfl⟩ := eE.surjective e'
    exact Sum.inl_ne_inr (huniq (.inr e'') ((hcol (.inr e'')).symm.trans (he'.trans h))).symm
  obtain ⟨sb, sa⟩ := isSeparated_append.1 sba
  have hopen : ∀ b' z a', movedWord b a [] s r = b' ++ z :: a' →
      ∀ e : TangleEnd C, keep red z.gen = some (.cup e) → e.1 = c →
        mate (evs (nf red a').word) z.left.length ≠ z.left.length + 1 :=
    fun b' z a' e₁ e hk he => mate_ne_movedWord iso₀ draw₀ (show red c from rfl) i₀ hi₀ huniq
      (s := s) ⟨(c, true), by simp [s], rfl⟩ (by simpa [s] using hb) (by simpa [s] using ha)
      sb sa sl₀ e₁ hk he
  -- the recoloured words with a coupon in the middle
  let K₀ : Val C := single [] (𝟙 (𝟙_ C))
  let bX := fun X => b.map (blueSlice (toColour c X))
  let aX := fun X => a.map (blueSlice (toColour c X))
  let rX := fun X => r.map (Prod.map (toColour c X) _root_.id)
  have pb : ∀ X, IsPath [] (bX X) ([] ++ ([(X, true), p] ++ rX X)) := fun X => by
    simpa [← hs' X, bX, rX, s] using
      hb.mapColours (toColour c X) (fun {_ _} box => substituteBox (toColour c X) box)
  have pa : ∀ X, IsPath ([] ++ ([(X, true), p] ++ rX X)) (aX X) [] := fun X => by
    simpa [← hs' X, aX, rX, s] using
      ha.mapColours (toColour c X) (fun {_ _} box => substituteBox (toColour c X) box)
  have pc : ∀ X (q : Box C [(X, true), p] [(X, true), p]),
      IsPath [] (bX X ++ (⟨[], .coupon q, rX X⟩ :: aX X)) [] := fun X q =>
    (pb X).append ⟨by simp [Slice.src, Generator.src], by
      simpa [Slice.tgt, Generator.tgt] using pa X⟩
  let V : ∀ X, Box C [(X, true), p] [(X, true), p] → k := fun X q =>
    diagramValue k ⟨_, pc X q⟩
  -- linear in the coupon
  have hV : ∀ X {α : Type _} [Fintype α] (co : α → k)
      (q : α → Box C [(X, true), p] [(X, true), p]),
      ∑ i, co i • q i = 0 → ∑ i, co i * V X (q i) = 0 := by
    intro X α _ co q hsum
    refine sum_mul_diagramValue_eq_zero_of_middle (l := []) (r := rX X) (pb X) (pa X)
      (fun i => SlicedTangle.couponDiagram (q i)) (fun i => ⟨_, pc X (q i)⟩) (fun i => ?_) ?_
    · simp [hslice, Slice.whisker]
    · simpa only [eval_coupon] using hsum
  -- a morphism is slid round the loop
  have hslide : ∀ i, V G (strandBox (proj i ≫ emb i) p) = V (U i) (strandBox (𝟙 (U i)) p) := by
    intro i
    simp only [V, diagramValue_eq_pullW]
    refine congrArg (Canon.endScalar k) ?_
    rw [← hep i]
    exact pullW_coupon_slide hj (Ne.symm hcp) (by simpa [s] using hb) (by simpa [s] using ha)
      sb sa hopen (proj i) (emb i)
  -- the bare loop
  have hbare : ∀ X, X ≠ c → value k (withLoops R K.toFramedLink (fun _ => X) hdK) =
      V X (strandBox (𝟙 X) p) := by
    intro X hX
    set σ := toColour c X
    have h₀ : (withLoops R K.toFramedLink (fun _ => X) hdK).IsIsotopic
        (U₀.substitute σ (substituteBox σ)) := by
      have e := substitute_withLoops_isIsotopic R K.toFramedLink (fun _ => c) σ
        (fun e => toColour_of_ne X (hcR e)) hdK
      rw [show (fun i : Fin K.toFramedLink.numComponents => σ c) = fun _ => X from
        funext fun _ => toColour_self c X] at e
      exact .trans _ _ _ (.symm _ _ e) iso₀.substitute
    have hd : IsDrawing (RibbonPicture.ofGraph (U₀.substitute σ (substituteBox σ)).1)
        (D₀.mapColours σ (fun {_ _} box => substituteBox σ box)) := by
      rw [RibbonPicture.ofGraph_substitute]
      exact draw₀.mapColours
    rw [value_eq_of_isDrawing h₀ hd]
    let dd : Fin 2 → SlicedTangle C (Box C) [(X, true), p] [(X, true), p] :=
      ![SlicedTangle.id _, SlicedTangle.couponDiagram (strandBox (𝟙 X) p)]
    let DD : Fin 2 → ClosedRibbonGraphDiagram C :=
      ![D₀.mapColours σ (fun {_ _} box => substituteBox σ box),
        ⟨_, pc X (strandBox (𝟙 X) p)⟩]
    have hid : strandBox (𝟙 X) p = 𝟙 (lineObj [(X, true), p]) := id_whiskerRight _ _
    have := sum_mul_diagramValue_eq_zero_of_middle (l := []) (r := rX X) (pb X) (pa X) dd DD
      (fun m => by
        fin_cases m
        · show (D₀.mapColours σ _).slices = _
          simp [SlicedTangle.mapColours, sl₀, dd, SlicedTangle.id, bX, aX, σ]
        · simp [DD, dd, hslice, Slice.whisker])
      (c := ![(1 : k), -1]) (by
        simp only [Fin.sum_univ_two, dd, Matrix.cons_val_zero, Matrix.cons_val_one,
          eval_coupon, one_smul, neg_smul, hid]
        exact add_neg_cancel _)
    simp only [Fin.sum_univ_two, DD, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      neg_mul] at this
    exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans this)
  -- the graph with the coupon
  have hRX : value k RX = V G f := by
    set σ := toColour c G
    let g : ∀ {s₀ t₀ : List (TangleEnd C)}, Box C s₀ t₀ →
        Box C (s₀.map (Prod.map σ _root_.id)) (t₀.map (Prod.map σ _root_.id)) :=
      fun {s₀ t₀} box => if e : s₀ = s ∧ t₀ = s then
        eqToHom (congrArg lineObj ((congrArg _ e.1).trans (hs' G))) ≫ f ≫
          eqToHom (congrArg lineObj ((congrArg _ e.2).trans (hs' G))).symm
      else substituteBox σ box
    have hgne : ∀ {s₀ t₀ : List (TangleEnd C)} (box : Box C s₀ t₀),
        (∀ z ∈ s₀ ++ t₀, ¬ red z.1) → g box = substituteBox σ box := fun {s₀ t₀} box hz =>
      dif_neg fun (e : s₀ = s ∧ t₀ = s) => hz (c, true)
        (List.mem_append_left _ (by rw [e.1]; simp [s])) rfl
    have hmap : ∀ {v : List (Sl C)}, IsSeparated red v →
        v.map (Slice.mapColours σ g) = v.map (blueSlice σ) := fun {v} hv =>
      List.map_congr_left fun y hy => by
        obtain ⟨l₀, q, r₀⟩ := y
        cases q with
        | coupon box =>
          simp [blueSlice, Slice.mapColours, Generator.mapColours,
            hgne box (isSeparated_iff.1 hv _ hy _ _ box rfl)]
        | _ => rfl
    have key : ∀ {u v : List (TangleEnd C)} (eu : u = [(G, true), p]) (ev : v = [(G, true), p])
        (l₀ r₀ : List (TangleEnd C)),
        (⟨l₀, .coupon (eqToHom (congrArg lineObj eu) ≫ f ≫
          eqToHom (congrArg lineObj ev).symm : Box C u v), r₀⟩ : Sl C) =
          ⟨l₀, .coupon f, r₀⟩ := by
      rintro _ _ rfl rfl l₀ r₀
      exact congrArg (fun q : Box C [(G, true), p] [(G, true), p] =>
        (⟨l₀, .coupon q, r₀⟩ : Sl C)) ((Category.id_comp _).trans (Category.comp_id _))
    have hcp' : ∀ l₀ r₀ : List (TangleEnd C),
        (⟨l₀, .coupon (𝟙 (lineObj s) : Box C s s), r₀⟩ : Sl C).mapColours σ g =
          ⟨l₀.map (Prod.map σ _root_.id), .coupon f, r₀.map (Prod.map σ _root_.id)⟩ :=
      fun l₀ r₀ => by
        simp only [Slice.mapColours, Generator.mapColours, g, and_self, dite_true]
        exact key (hs' G) (hs' G) _ _
    -- the graph to which the coupon belongs
    have hT₀ : (RibbonPicture.ofGraph T.1).mapColours σ (substituteBox σ) =
        RibbonPicture.ofGraph (withLoops R K.toFramedLink (fun _ => G) hdK).1 := by
      rw [mapColours_withLoops, RibbonPicture.mapColours_ofGraph_eq_self R.1
          fun e => toColour_of_ne G (hcR e),
        show σ ∘ (fun _ : Fin K.toFramedLink.numComponents => c) = fun _ => G from
          funext fun _ => toColour_self c G,
        ← RibbonPicture.ofGraph_union _ R.1 (by rwa [FramedLink.image_toRibbonGraph])]
      rfl
    have oX : (RibbonPicture.ofGraph (T'.substitute σ g).1).restrict closedBoxᶜ =
        (RibbonPicture.ofGraph RX.1).restrict closedBoxᶜ := by
      rw [RibbonPicture.ofGraph_substitute, RibbonPicture.restrict_mapColours, hout', ← hout,
        ← hT₀, RibbonPicture.restrict_mapColours]
      refine Prod.ext rfl (Set.image_congr fun q hq => ?_)
      obtain ⟨⟨m, rfl⟩, -⟩ := hq
      exact Prod.ext rfl (by simp [hgne (T.1.label m).box (hcoup m)])
    have hdr : ∀ {u : List (TangleEnd C)} (_ : u = [(G, true), p]) {P : SpacePicture C (Box C)}
        (D : SlicedTangle C (Box C) u u),
        D.slices = [(⟨[], .coupon f, []⟩ : Sl C)] → IsDrawing P D →
          IsDrawing P (SlicedTangle.couponDiagram f) := by
      rintro _ rfl P D hD₂ h₂
      rwa [show SlicedTangle.couponDiagram f = D from SlicedTangle.ext ((hslice f).trans hD₂.symm)]
    have iX : IsDrawing ((RibbonPicture.ofGraph (T'.substitute σ g).1).restrict closedBox)
        (SlicedTangle.couponDiagram f) := by
      rw [RibbonPicture.ofGraph_substitute, RibbonPicture.restrict_mapColours]
      refine hdr (hs' G) _ ?_ hin'.mapColours
      simp [SlicedTangle.mapColours, hslice, hcp']
    have hrow' : ∀ {u : List (TangleEnd C)} (e : u = [(G, true), p]) {P : SpacePicture C (Box C)}
        {y : Fin 2 → ℝ} {lo hi : ℝ}, IsStraightRow P u (y ∘ Fin.cast (by rw [e]; rfl)) lo hi →
          IsStraightRow P [(G, true), p] y lo hi := by
      rintro _ rfl P y lo hi h₂
      exact h₂
    have hT' : IsStraightRow (RibbonPicture.ofGraph (T'.substitute σ g).1) [(G, true), p] x
          (-(1 + δ)) (-1) ∧
        IsStraightRow (RibbonPicture.ofGraph (T'.substitute σ g).1) [(G, true), p] x' 1
          (1 + δ) := by
      refine ⟨hrow' (hs' G) ?_, hrow' (hs' G) ?_⟩
      · rw [RibbonPicture.ofGraph_substitute]
        exact hlo.mapColours
      · rw [RibbonPicture.ofGraph_substitute]
        exact hhi.mapColours
    have e := sum_mul_value_eq_zero_of_substitution (k := k) ![RX, T'.substitute σ g] ![(1 : k), -1]
      (fun _ => SlicedTangle.couponDiagram f)
      (fun m n => by fin_cases m <;> fin_cases n <;> first | rfl | exact oX.symm | exact oX)
      (fun m => by fin_cases m <;> assumption) hδ (x := x) (x' := x')
      (Fin.forall_fin_two.2 ⟨hrowX, hT'⟩) (by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul]
        exact add_neg_cancel _)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      neg_mul] at e
    have draw : IsDrawing (RibbonPicture.ofGraph (U₁.substitute σ g).1)
        (D₁.mapColours σ g) := by
      rw [RibbonPicture.ofGraph_substitute]
      exact draw₁.mapColours
    refine (eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans e)).trans
      ((value_eq_of_isDrawing iso₁.substitute draw).trans ?_)
    refine congrArg (diagramValue k) (SlicedTangle.ext ?_)
    show D₁.slices.map (Slice.mapColours σ g) = _
    rw [sl₁, List.map_append, List.map_cons, hmap sb, hmap sa, hcp']
    rfl
  -- linearity
  have hlin := hV G (α := Option ι) (fun o => o.elim (-1) w)
    (fun o => o.elim f fun i => strandBox (proj i ≫ emb i) p) (by
      rw [Fintype.sum_option]
      simp [hf])
  rw [Fintype.sum_option] at hlin
  simp only [Option.elim, neg_mul, one_mul] at hlin
  rw [hRX, neg_add_eq_zero.1 hlin]
  exact Finset.sum_congr rfl fun i _ => by rw [hbare _ (hcU i), hslide i]

end SkeinStructure.GraphBasis

end
