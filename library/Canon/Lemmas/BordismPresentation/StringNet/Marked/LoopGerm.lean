import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossClass
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopPolygon

/-!
# The normal form of a marked dual graph with a loop

At small heights a marked dual graph with a small loop round a vertex has the normal form which the
operator of loops gives to the normal form of the graph, if the marked polygons have the readings of
this normal form.

## Main results

* `BordismPresentation.StringNets.hasMarkedGerm_loop`: the normal form with a loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold
open _root_.StringNet (walk boundaryWord discSource)

universe w s v u t

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {k : Type w} [Field k] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {o : _root_.StringNet.Orientation M} {Y : F → Option (Center C)} {Δ : CellDecomposition σ M base}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Without a marked point nothing is bent. -/
theorem bendDisc_none_heq {x : Option (Center C)} (hx : x = none) {W : C} {φ : discSource x ⟶ W}
    {φ' : 𝟙_ C ⟶ W} (h : HEq φ' φ) : HEq (bendDisc x φ) φ' := by
  subst hx
  exact h.symm

variable (k) in
/-- **The normal form of a marked dual graph with a loop** round the vertex `p`: away from the edges
from the marked points the graph `G'` is the dual graph `G₀` with the loop, and the marked polygons
have the readings of this normal form. -/
theorem hasMarkedGerm_loop (hC : IsUnitCentral C)
    (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f)) {X : E → C}
    {ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f} {A : C} {p : V} {h : ℂ → S} {t₀ : ℝ}
    {time place span : D → ℝ} {arc : D → ℝ → ℂ} (Hc : IsCornerLoop Δ p h time place span arc)
    (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) {G' : ColouredGraph C σ univ}
    (hmark : IsMarkedGraph (range Δ.point) (slantArc Δ) (discColour Y) G'.toGraphData)
    {G₀ : ColouredGraph C σ (range Δ.point)ᶜ} {ψ₀ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f}
    (hG₀ : IsDualGraph Δ o X ψ₀ G₀)
    (hψ₀ : ∀ f ∉ {f | (Y f).isSome}, HEq (centreColour ψ f) (ψ₀ f))
    (hK : Disjoint G₀.support (h '' unitSquare)) {L : ColouredGraph C σ (range Δ.point)ᶜ}
    (hL : L.toGraphData = loopData G₀.toGraphData (shiftPath (h ∘ rim) t₀) A)
    (hag : G'.AgreeOutside L.toGraphData (markedRays Δ {f | (Y f).isSome}))
    (hstart : ∀ f, Y f = none → shiftPath (h ∘ rim) t₀ 0 ∉ Δ.cell f '' openUnitSquare)
    (hface : ∀ f y (ψy : y.1 ⟶ boundaryWord M o base.1 X f), Y f = some y → HEq ψy (ψ f) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), IsFaceValue G'.toGraphData (faceDisc Δ η f)
        ((y.1, false) :: (walk M (base.1 f)).flatMap
          (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e)))
        (bendDisc (some y) (discCornerValue o base.1 p A X f (some y) ψy))) :
    HasMarkedGerm Δ (lineClass k base Y) G' fun _ =>
      _root_.StringNet.extendedLoops k M o base.1 Y (_root_.StringNet.loopAt p A)
        (_root_.StringNet.extendedMk k M o base.1 Y X ψ) := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  obtain ⟨D₀, hD, -, H, -, hH, -⟩ := exists_isTrimmed (fun f f' e => hΦ e) hmark hmark
    isClosed_empty (empty_disjoint _) (agreeOutside_self G' ∅)
  obtain ⟨vf, ve, pl, tm, ln, dr, HE, hcol, hhe⟩ := exists_isExitFamily hG₀
  obtain ⟨D₂, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := L
  dsimp only at hL
  subst hL
  let L : ColouredGraph C σ (range Δ.point)ᶜ := ⟨loopData G₀.toGraphData
    (shiftPath (h ∘ rim) t₀) A, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩
  obtain ⟨_, _, _, _, -, -, hev⟩ := exists_cornerNormal (L := L) hC HE hcol hhe Hc hK ht₀ rfl
  refine ⟨hmark, D₀, H, hD, hH, ?_⟩
  have ht : ∀ f (W : List (C × Bool)), discTarget (Y f) (lineObj W) =
      lineObj (oppositeLine (markLine (discColour Y) f) ++ W) := fun f W => by
    rw [markLine_discColour f]
    rcases Y f with _ | y <;> rfl
  let φ : ∀ f, 𝟙_ C ⟶ lineObj (oppositeLine (markLine (discColour Y) f) ++
      (walk M (base.1 f)).flatMap
        (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e))) := fun f =>
    bendDisc (Y f) (discCornerValue o base.1 p A X f (Y f) (ψ f)) ≫ eqToHom (ht f _)
  have hφ : ∀ f, HEq (φ f) (bendDisc (Y f) (discCornerValue o base.1 p A X f (Y f) (ψ f))) :=
    fun f => comp_eqToHom_heq _ _
  have hfaces : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ f, IsFaceValue G'.toGraphData (faceDisc Δ η f) _ (φ f) :=
    eventually_all.2 fun f => by
      have key : ∀ x (_ : Y f = x) (ψx : discSource x ⟶ boundaryWord M o base.1 X f),
          HEq ψx (ψ f) → HEq (bendDisc x (discCornerValue o base.1 p A X f x ψx)) (φ f) := by
        rintro _ rfl _ ⟨⟩
        exact (hφ f).symm
      obtain ⟨x, hx, ψx, hψx⟩ : ∃ x, ∃ _ : Y f = x, ∃ ψx : discSource x ⟶ boundaryWord M o base.1 X f,
          HEq ψx (ψ f) := ⟨_, rfl, _, HEq.rfl⟩
      rcases x with _ | y
      · have hf₀ : HEq (ψ₀ f) (ψ f) := (hψ₀ f (by simp [hx])).symm.trans
          ((comp_eqToHom_heq _ _).trans ((bendDisc_none_heq hx hψx).trans hψx))
        filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with η hη hη2
        refine (IsFaceValue.of_agreeOutside (G := L) G' (isClosed_markedRays Δ _) hag.symm ?_
          (hη.2.2 f (hstart f hx))).congr (by rw [markLine_discColour, hx]; rfl)
            (key none hx (ψ₀ f) hf₀)
        refine disjoint_left.2 ?_
        rintro _ ⟨w, hw, rfl⟩ hz
        have hwo : shrink η w ∈ openUnitSquare := homothety_mem_openUnitSquare
          ⟨by linarith [hη2.2], by linarith [hη2.1]⟩ hw
        obtain ⟨f', hf', w', hw', e⟩ := mem_cell_of_mem_markedRays hz fun hp =>
          Δ.cell_notMem f _ hwo (.inl hp)
        obtain rfl : f' = f := by
          by_contra hne
          exact Δ.cell_disjoint _ _ hne _ hw' _ hwo e
        simp [hx] at hf'
      · exact (hface f y ψx hx hψx).mono fun η h =>
          h.congr (by rw [markLine_discColour, hx]; rfl) (key (some y) hx ψx hψx)
  filter_upwards [hev, hfaces, hH.eventually_isBandValue (G := L) hD hag] with η h1 h2 h3
  exact ⟨crossLine o p A X, fun e => oppositeLine (crossLine o p A X e),
    fun e => linePairing.cup (oppositeLine (crossLine o p A X e)), φ,
    fun d hd => h3 _ _ _ _ (h1.2.1 d hd), h2, (sidesValue_discCornerValue k p A X ψ φ hφ).symm⟩

end BordismPresentation.StringNets
