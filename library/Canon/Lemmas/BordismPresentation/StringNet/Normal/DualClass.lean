import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualFace

/-!
# Dual graphs are normal

At every small height the normal form of a dual graph is the class of its data: one strand across
every edge and the colour of a vertex in every polygon.

## Main results

* `BordismPresentation.StringNets.sidesValue_strands`: the value on single strands on the sides.
* `BordismPresentation.StringNets.eventually_isNormalAt`: dual graphs are normal.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet

universe w s v u t

section Algebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The value of a strand bent is the strand. -/
theorem bend_turnOn (X : C) :
    linePairing.bend [(X, false)] rfl (turnOn (X, true) :
      listObj lineLetter [] ⟶ listObj lineLetter (oppositeLine [(X, false)] ++ [(X, false)])) =
      𝟙 _ := by
  have h : linePairing.cup [((X, false) : C × Bool)] = turnOn (X, true) := by
    rw [cup_singleton]
    rfl
  rw [← h]
  exact linePairing.bend_cup _ _

/-- The opposite of one strand as the dual of its product. -/
theorem toDual_singleton (X : C) :
    toDual [(X, true)] = (ρ_ (Xᘁ : C)).hom ≫ ((ρ_ X).homᘁ : (Xᘁ : C) ⟶ _) := by
  have h := mate_out (C := C) ((ρ_ X).hom : X ⊗ 𝟙_ C ⟶ X)
  have e : (ρ_ (X ⊗ 𝟙_ C)).hom =
      (ρ_ (X ⊗ 𝟙_ C)).hom ≫ (ρ_ X).hom ≫ (ρ_ X).inv := by simp
  refine (congrArg (· ≫ (ρ_ ((lineObj [(X, true)])ᘁ : C)).hom) ((congrArg
    (linePairing.mate (A := [(X ⊗ 𝟙_ C, true)]) (B := [(X, true)])) e).trans h)).trans ?_
  change ((ρ_ (Xᘁ : C)).hom ≫ ((ρ_ X).homᘁ) ≫ (ρ_ ((X ⊗ 𝟙_ C)ᘁ : C)).inv) ≫
    (ρ_ ((X ⊗ 𝟙_ C)ᘁ : C)).hom = _
  simp

/-- The map from one strand to the source of the slide along the unitor. -/
def strandMap (X : C) : ∀ b : Bool,
    lineObj [(X, b)] ⟶ _root_.StringNet.mixed b (lineObj [(X, true)]) X
  | true => 𝟙 _
  | false => (ρ_ (Xᘁ : C)).hom

omit [PivotalCategoryB C] in
/-- Slid to the far end it is the unitor. -/
theorem strandMap_toTarget (X : C) : ∀ b : Bool,
    strandMap X b ≫ _root_.StringNet.toTarget b ((ρ_ X).hom : lineObj [(X, true)] ⟶ X) =
      (ρ_ (lineLetter (X, b))).hom
  | true => Category.id_comp _
  | false => Category.comp_id _

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- Single letters in blocks are the same word. -/
theorem blockMap_single {κ ι : Type*} {A : ι → C} {B : κ → C} (s : κ → List ι) (a : κ → ι)
    (hs : ∀ x, s x = [a x]) (hB : ∀ x, A (a x) = B x) :
    ∀ (l : List κ) (h : listObj A (l.flatMap s) = listObj B l),
      blockMap s (fun x => eqToHom (congrArg (listObj A) (hs x)) ≫ (ρ_ (A (a x))).hom ≫
        eqToHom (hB x)) l = eqToHom h := by
  obtain rfl : B = fun x => A (a x) := funext fun x => (hB x).symm
  obtain rfl : s = fun x => [a x] := funext hs
  intro l
  induction l with
  | nil => intro h; rfl
  | cons x l ih =>
    intro h
    have hl : listObj A (l.flatMap fun x => [a x]) = listObj (fun x => A (a x)) l :=
      listObj_eq_of_map_eq (by simp [← List.map_eq_flatMap, Function.comp_def])
    rw [blockMap_cons, ih hl]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    calc _ = A (a x) ◁ eqToHom hl := by
          change (A (a x) ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫
            ((ρ_ (A (a x))).hom ⊗ₘ eqToHom hl) = _
          simp [tensorHom_def]
      _ = eqToHom h := by
          have key : ∀ {P Q : C} (e : P = Q) (e' : A (a x) ⊗ P = A (a x) ⊗ Q),
              A (a x) ◁ eqToHom e = eqToHom e' := by
            intro P Q e e'
            subst e
            simp
          exact key hl h

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : _root_.StringNet.Orientation M} {base : F → D} {U : F → C} {N : Type*}
  {cls : ∀ X : E → C, (∀ f, U f ⟶ _root_.StringNet.boundaryWord M o base X f) → N}

/-- **Single strands on the sides give the value on their colouring.** -/
theorem sidesValue_strands (hcls : SlidesAlong o base cls) (X : E → C)
    (hflat : ∀ f, (_root_.StringNet.walk M (base f)).flatMap
        (sideWord o (fun e => [(X e, true)]) fun e => [(X e, false)]) =
      (_root_.StringNet.walk M (base f)).map fun d => (X (M.edge d), o.1 d))
    (φ : ∀ f, U f ⟶
      lineObj ((_root_.StringNet.walk M (base f)).map fun d => (X (M.edge d), o.1 d)))
    (ψ : ∀ f, U f ⟶ _root_.StringNet.boundaryWord M o base X f)
    (hψ : ∀ f, ∃ h, φ f ≫ eqToHom h = ψ f) :
    sidesValue o cls (fun e => [(X e, true)]) (fun e => [(X e, false)])
        (fun e => turnOn (X e, true)) (fun f => φ f ≫ castLine (hflat f).symm) = cls X ψ := by
  set T : E → List (C × Bool) := fun e => [(X e, true)] with hT
  set B : E → List (C × Bool) := fun e => [(X e, false)] with hB
  have hs : ∀ d, sideWord o T B d = [(X (M.edge d), o.1 d)] := fun d => by
    cases h : o.1 d <;> simp [sideWord, h, hT, hB]
  let g : ∀ e, lineObj (T e) ⟶ X e := fun e => (ρ_ (X e)).hom
  let Z : D → C := fun d => _root_.StringNet.mixed (o.1 d) (lineObj (T (M.edge d))) (X (M.edge d))
  let m : ∀ d, lineObj (sideWord o T B d) ⟶ Z d := fun d =>
    castLine (hs d) ≫ strandMap (X (M.edge d)) (o.1 d)
  have hsrc : ∀ d, listMap (fun x => 𝟙 (lineLetter x)) (sideWord o T B d) ≫
      sideMap o T B (fun e => turnOn (X e, true)) d =
        m d ≫ _root_.StringNet.toSource (o.1 d) (g (M.edge d)) := by
    intro d
    erw [listMap_id, Category.id_comp]
    have key : ∀ (b : Bool) (hb : o.1 d = b), sideMap o T B (fun e => turnOn (X e, true)) d =
        castLine (show sideWord o T B d = [(X (M.edge d), b)] by rw [hs, hb]) ≫
          (strandMap (X (M.edge d)) b ≫ _root_.StringNet.toSource b (g (M.edge d))) ≫
            eqToHom (by rw [← hb]) := by
      intro b hb
      cases b
      · simp only [sideMap, dif_neg (show ¬ o.1 d = true by simp [hb])]
        refine congrArg (castLine _ ≫ ·) ?_
        refine (congrArg (fun z => z ≫ toDual (T (M.edge d)) ≫ eqToHom _)
          (bend_turnOn (X (M.edge d)))).trans ?_
        refine (Category.id_comp _).trans ?_
        exact congrArg (fun z => z ≫ eqToHom _) (toDual_singleton (X (M.edge d)))
      · simp only [sideMap, dif_pos hb]
        rw [show strandMap (X (M.edge d)) true ≫
          _root_.StringNet.toSource true (g (M.edge d)) = 𝟙 (lineObj (T (M.edge d))) from
          Category.id_comp _]
        refine ((congrArg (castLine _ ≫ ·) (Category.id_comp _)).trans ?_).symm
        exact eqToHom_trans _ _
    refine (key _ rfl).trans ?_
    exact (congrArg (castLine _ ≫ ·) (Category.comp_id _)).trans (Category.assoc _ _ _).symm
  let r : ∀ d, lineObj (sideWord o T B d) ⟶ _root_.StringNet.leg M o X d := fun d =>
    eqToHom (congrArg (listObj lineLetter) (hs d)) ≫
      (ρ_ (lineLetter (X (M.edge d), o.1 d))).hom ≫
        eqToHom (rfl : lineLetter (X (M.edge d), o.1 d) = _root_.StringNet.leg M o X d)
  have htgt : ∀ d, listMap (fun x => 𝟙 (lineLetter x)) (sideWord o T B d) ≫ r d =
      m d ≫ _root_.StringNet.toTarget (o.1 d) (g (M.edge d)) := by
    intro d
    erw [listMap_id, Category.id_comp]
    refine (congrArg (castLine (hs d) ≫ ·) ((Category.comp_id _).trans
      (strandMap_toTarget (X (M.edge d)) (o.1 d)).symm)).trans ?_
    exact (Category.assoc _ _ _).symm
  have := hcls (X := fun e => lineObj (T e)) (Y := X) g
    fun f => (φ f ≫ castLine (hflat f).symm) ≫
      blockMap (sideWord o T B) m (_root_.StringNet.walk M (base f))
  refine Eq.trans ?_ (this.trans ?_)
  · dsimp only [sidesValue]
    congr 1
    funext f
    have h := blockMap_naturality (sideWord o T B) m _ _ _ hsrc
      (_root_.StringNet.walk M (base f))
    rw [listMap_id, Category.id_comp] at h
    rw [Category.assoc, h]
    exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
  · congr 1
    funext f
    have h := blockMap_naturality (sideWord o T B) m _ _ _ htgt
      (_root_.StringNet.walk M (base f))
    rw [listMap_id, Category.id_comp] at h
    obtain ⟨he, hψf⟩ := hψ f
    rw [Category.assoc, ← h, ← hψf,
      blockMap_single (sideWord o T B) (fun d => (X (M.edge d), o.1 d)) hs (fun _ => rfl) _
        ((congrArg (listObj lineLetter) (hflat f)).trans he)]
    rw [Category.assoc]
    exact congrArg (φ f ≫ ·) (eqToHom_trans _ _)

end Algebra

open scoped Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {o : _root_.StringNet.Orientation M}

/-- **Dual graphs are normal at every small height.** -/
theorem eventually_isNormalAt (hC : IsUnitCentral C) {X : E → C}
    {ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f}
    {G : ColouredGraph C σ (range Δ.point)ᶜ} (hG : IsDualGraph Δ o X ψ G) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsNormalAt k Δ o G.toGraphData η
      (_root_.StringNet.mk k M o base.1 X ψ) := by
  obtain ⟨vf, ve, place, time, len, dir, H, hcol, hhe⟩ := exists_isExitFamily hG
  obtain rfl : X = fun e => G.colour (ve e) := funext fun e => (hcol e).symm
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hb : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, o.1 d = true → IsBandValue G.toGraphData (bandDisc Δ η d)
      [(G.colour (ve (M.edge d)), false)] [(G.colour (ve (M.edge d)), true)]
      (turnOn (G.colour (ve (M.edge d)), true)) := eventually_all.2 fun d => by
    by_cases hd : o.1 d = true
    · exact (eventually_isBandValue H hd).mono fun η h _ => h
    · exact Eventually.of_forall fun η h => absurd h hd
  filter_upwards [hb, eventually_all.2 fun f => eventually_isFaceValue hC H f (hhe f).1]
    with η hb hf
  have hends : ∀ f, G.ends (vf f) = (_root_.StringNet.walk M (base.1 f)).map
      fun d => (G.colour (ve (M.edge d)), o.1 d) := fun f => by
    simp [GraphData.ends, (hhe f).1, Function.comp_def]
  have hflat : ∀ f, (_root_.StringNet.walk M (base.1 f)).flatMap
      (sideWord o (fun e => [(G.colour (ve e), true)]) fun e => [(G.colour (ve e), false)]) =
      (_root_.StringNet.walk M (base.1 f)).map fun d => (G.colour (ve (M.edge d)), o.1 d) := by
    intro f
    rw [List.map_eq_flatMap]
    exact congrArg (List.flatMap · _) (funext fun d => by
      cases h : o.1 d <;> simp [sideWord, h])
  refine ⟨fun e => [(G.colour (ve e), true)], fun e => [(G.colour (ve e), false)],
    fun e => turnOn (G.colour (ve e), true),
    fun f => (G.vertexColour (vf f) ≫ castLine (hends f)) ≫ castLine (hflat f).symm,
    hb, fun f => ?_, (sidesValue_strands (fun _ _ => _root_.StringNet.mk_slide) _ hflat _ ψ
      fun f => ?_).symm⟩
  · obtain ⟨L, hL, e, hv⟩ := hf f
    refine ⟨L, hL, e.trans ((hends f).trans (hflat f).symm), ?_⟩
    simpa [castLine] using hv
  · obtain ⟨h, hψ⟩ := (hhe f).2
    exact ⟨(congrArg lineObj (hends f)).symm.trans h, by rw [← hψ]; simp [castLine]⟩

end BordismPresentation.StringNets
