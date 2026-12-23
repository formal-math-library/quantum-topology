import Canon.Lemmas.BordismPresentation.StringNet.Normal.Discs
import Canon.Lemmas.BordismPresentation.StringNet.Normal.RimList
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Sides

/-!
# The normal form of a graph at a height

At a small height a graph has a value in every band and in every shrunk polygon, on legs listed
along the rim.  The values give the colouring of the dual graph by the lines on the sides: the
normal form of the graph at this height.

## Main definitions and results

* `BordismPresentation.StringNets.IsBandValue`, `IsFaceValue`: the readings.
* `BordismPresentation.StringNets.IsNormalAt`: the normal form at a height.
* `BordismPresentation.StringNets.IsNormalAt.eq`: it is unique when values are.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {C : Type u}

theorem oppositeLine_injective {B B' : List (C × Bool)}
    (h : oppositeLine B = oppositeLine B') : B = B' :=
  List.map_injective_iff.2 (fun a b e => by
    have := congrArg opposite e
    rwa [opposite_opposite, opposite_opposite] at this) (List.reverse_injective h)

/-- A list of legs on the bottom and then on the top splits in one way. -/
theorem split_eq {Lb Lt Lb' Lt' : List (Leg C)} (hb : ∀ x ∈ Lb, x.point.im = 0)
    (ht : ∀ x ∈ Lt, x.point.im = 1) (hb' : ∀ x ∈ Lb', x.point.im = 0)
    (ht' : ∀ x ∈ Lt', x.point.im = 1) (e : Lb ++ Lt = Lb' ++ Lt') : Lb = Lb' ∧ Lt = Lt' := by
  have key : ∀ {A B : List (Leg C)}, (∀ x ∈ A, x.point.im = 0) → (∀ x ∈ B, x.point.im = 1) →
      (A ++ B).filter (fun x => decide (x.point.im = 0)) = A := fun {A B} hA hB => by
    rw [List.filter_append, List.filter_eq_self.2 fun x hx => by simp [hA x hx],
      List.filter_eq_nil_iff.2 fun x hx => by simp [hB x hx], List.append_nil]
  have h1 : Lb = Lb' := by rw [← key hb ht, e, key hb' ht']
  exact ⟨h1, List.append_cancel_left (h1 ▸ e)⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s}

/-- A value on legs listed along the rim with the colours `ℓ`. -/
def IsFaceValue (G : GraphData C S) (h : ℂ → S) (ℓ : List (C × Bool))
    (c : 𝟙_ C ⟶ lineObj ℓ) : Prop :=
  ∃ L : List (Leg C), IsRimList L ∧
    ∃ e : L.map Leg.colour = ℓ, HasValue G h unitSquare L (c ≫ castLine e.symm)

/-- A value on legs listed along the rim, all on the bottom or on the top, the lines `B` and `T`
seen from outside. -/
def IsBandValue (G : GraphData C S) (h : ℂ → S) (B T : List (C × Bool))
    (c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)) : Prop :=
  ∃ Lb Lt : List (Leg C), IsRimList (Lb ++ Lt) ∧ (∀ x ∈ Lb, x.point.im = 0) ∧
    (∀ x ∈ Lt, x.point.im = 1) ∧
    ∃ (hb : Lb.map Leg.colour = oppositeLine B) (ht : Lt.map Leg.colour = oppositeLine T),
      HasValue G h unitSquare (Lb ++ Lt) (c ≫ castLine (by rw [List.map_append, hb, ht]))

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

/-- Values on given legs are unique for the graph in the discs of a part of the surface. -/
def ValuesUnique (σ : SurfaceOrientation S) (U : Set S) (G : GraphData C S) : Prop :=
  ∀ (h : ℂ → S) (L : List (Leg C)) (c c' : 𝟙_ C ⟶ legsObj L), IsEmbeddedDisc σ U h →
    HasValue G h unitSquare L c → HasValue G h unitSquare L c' → c = c'

variable [T2Space S] {U U' : Set S}

/-- The reading of a face is unique. -/
theorem IsFaceValue.eq (G : ColouredGraph C σ U') (hG : ValuesUnique σ U G.toGraphData)
    {h : ℂ → S} (hd : IsEmbeddedDisc σ U h) {ℓ ℓ' : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj ℓ} {c' : 𝟙_ C ⟶ lineObj ℓ'} (H : IsFaceValue G.toGraphData h ℓ c)
    (H' : IsFaceValue G.toGraphData h ℓ' c') : HEq c c' := by
  obtain ⟨L, hL, rfl, hv⟩ := H
  obtain ⟨L', hL', rfl, hv'⟩ := H'
  obtain rfl := isRimList_unique G (hasLegs_of_hasValue G hd hv isPiece_unitSquare)
    (hasLegs_of_hasValue G hd hv' isPiece_unitSquare) hL hL'
  have := hG h L _ _ hd hv hv'
  simpa [castLine] using this

/-- The reading of a band is unique. -/
theorem IsBandValue.eq (G : ColouredGraph C σ U') (hG : ValuesUnique σ U G.toGraphData)
    {h : ℂ → S} (hd : IsEmbeddedDisc σ U h) {B T B' T' : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)}
    {c' : 𝟙_ C ⟶ lineObj (oppositeLine B' ++ oppositeLine T')}
    (H : IsBandValue G.toGraphData h B T c) (H' : IsBandValue G.toGraphData h B' T' c') :
    B = B' ∧ T = T' ∧ HEq c c' := by
  obtain ⟨Lb, Lt, hL, h0, h1, hb, ht, hv⟩ := H
  obtain ⟨Lb', Lt', hL', h0', h1', hb', ht', hv'⟩ := H'
  obtain ⟨rfl, rfl⟩ := split_eq h0 h1 h0' h1' (isRimList_unique G
    (hasLegs_of_hasValue G hd hv isPiece_unitSquare)
    (hasLegs_of_hasValue G hd hv' isPiece_unitSquare) hL hL')
  obtain rfl := oppositeLine_injective (hb.symm.trans hb')
  obtain rfl := oppositeLine_injective (ht.symm.trans ht')
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  exact (cancel_mono (castLine _)).1 (hG h _ _ _ hd hv hv')

section Normal

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
  (o : _root_.StringNet.Orientation M)

/-- The normal form of a graph at the height `η` is `z`. -/
def IsNormalAt (G : GraphData C S) (η : ℝ) (z : _root_.StringNet.space k C M o base.1) : Prop :=
  ∃ (T B : E → List (C × Bool))
    (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (B e) ++ oppositeLine (T e)))
    (φ : ∀ f, 𝟙_ C ⟶ lineObj ((_root_.StringNet.walk M (base.1 f)).flatMap (sideWord o T B))),
    (∀ d, o.1 d = true →
      IsBandValue G (bandDisc Δ η d) (B (M.edge d)) (T (M.edge d)) (c (M.edge d))) ∧
    (∀ f, IsFaceValue G (faceDisc Δ η f) _ (φ f)) ∧
    z = sidesClass o k base.1 T B c φ

omit [T2Space S] in
theorem exists_positive_dart (e : E) : ∃ d, M.edge d = e ∧ o.1 d = true := by
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  cases h : o.1 d
  · exact ⟨M.flip d, ((M.edge_eq_iff _ _).2 (.inr rfl)).symm, by rw [o.2, h]; rfl⟩
  · exact ⟨d, rfl, h⟩

variable {k Δ o}

/-- **The normal form at a height is unique.** -/
theorem IsNormalAt.eq (G : ColouredGraph C σ U')
    (hG : ValuesUnique σ (range Δ.point)ᶜ G.toGraphData) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {z z' : _root_.StringNet.space k C M o base.1}
    (H : IsNormalAt k Δ o G.toGraphData η z) (H' : IsNormalAt k Δ o G.toGraphData η z') :
    z = z' := by
  obtain ⟨T, B, c, φ, hb, hf, rfl⟩ := H
  obtain ⟨T', B', c', φ', hb', hf', rfl⟩ := H'
  have key : ∀ e, B e = B' e ∧ T e = T' e ∧ HEq (c e) (c' e) := fun e => by
    obtain ⟨d, rfl, hd⟩ := exists_positive_dart o e
    exact IsBandValue.eq G hG (isEmbeddedDisc_bandDisc Δ hη d) (hb d hd) (hb' d hd)
  obtain rfl : B = B' := funext fun e => (key e).1
  obtain rfl : T = T' := funext fun e => (key e).2.1
  obtain rfl : c = c' := funext fun e => eq_of_heq (key e).2.2
  obtain rfl : φ = φ' := funext fun f => eq_of_heq
    (IsFaceValue.eq G hG (isEmbeddedDisc_faceDisc Δ hη f) (hf f) (hf' f))
  rfl

end Normal

end BordismPresentation.StringNets
