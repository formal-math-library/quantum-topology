/-
The networks of two models at the seams of a sheet of the glued model.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.PieceMaps
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamPiecesExists

/-!
# The pieces of a glued sheet

A sheet of a glued model is covered by sheets of the two models, which meet along the circles of
the common end in it.  Networks of the prescription on the sheets of the models are the networks
of these pieces at its seams; the bicollar of the sheet sees them as the models do.

## Main results

* `FieldTheoryResults.RTDefect.exists_modelPieces`: the pieces.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S₀ S₁ S₂ : BordismB.ExtendedSurface}
  {P : CircleModel θ S₀} {Q : CircleModel θ S₁} {R : CircleModel θ S₂}
  {V : BordismB S₀.surface S₁.surface} {V' : BordismB S₁.surface S₂.surface}
  {X : BordismB S₀.surface S₂.surface} {j₁ : V.carrier → X.carrier}
  {j₂ : V'.carrier → X.carrier} {M : WallModel k P Q V} {M' : WallModel k Q R V'}
  {N : WallModel k P R X}

/-- A point of a middle in the outgoing end is on the circle of a common seam. -/
theorem exists_seam_of_band_out {a : Fin M.count} {x : (M.sheet a).carrier} {y : S₁.surface.carrier}
    (he : M.band a (x, 0) = V.outCollar (halfLineMk 0, y)) :
    ∃ l z, sigmaRim M (.inr l) (halfLineMk 0, z) = ⟨a, x⟩ ∧ y = Q.annulus l (z, 0) := by
  have hx : x ∈ (𝓡∂ 2).boundary (M.sheet a).carrier := (band_mem_boundary_iff M a x 0).1 (by
    rw [he, V.boundary_eq]
    exact Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  obtain ⟨c, z, hcz⟩ := M.boundary_eq a x hx
  obtain ⟨δ, hδ, hp⟩ := M.exists_product
  have hp' := hp _ ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hδ) z 0
  obtain ⟨rfl, hz⟩ := Sigma.mk.inj_iff.1 hcz
  obtain rfl := eq_of_heq hz
  rcases c with l | l
  · rw [hp'.1 l] at he
    exact absurd he (V.inCollar_ne_outCollar _ _)
  · rw [hp'.2 l] at he
    exact ⟨l, z, rfl, (congrArg Prod.snd (V.injective_outCollar he)).symm⟩

/-- A point of a middle in the incoming end is on the circle of a common seam. -/
theorem exists_seam_of_band_in {a : Fin M'.count} {x : (M'.sheet a).carrier}
    {y : S₁.surface.carrier} (he : M'.band a (x, 0) = V'.inCollar (halfLineMk 0, y)) :
    ∃ l z, sigmaRim M' (.inl l) (halfLineMk 0, z) = ⟨a, x⟩ ∧ y = Q.annulus l (z, 0) := by
  have hx : x ∈ (𝓡∂ 2).boundary (M'.sheet a).carrier := (band_mem_boundary_iff M' a x 0).1 (by
    rw [he, V'.boundary_eq]
    exact Or.inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  obtain ⟨c, z, hcz⟩ := M'.boundary_eq a x hx
  obtain ⟨δ, hδ, hp⟩ := M'.exists_product
  have hp' := hp _ ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hδ) z 0
  obtain ⟨rfl, hz⟩ := Sigma.mk.inj_iff.1 hcz
  obtain rfl := eq_of_heq hz
  rcases c with l | l
  · rw [hp'.1 l] at he
    exact ⟨l, z, rfl, (congrArg Prod.snd (V'.injective_inCollar he)).symm⟩
  · rw [hp'.2 l] at he
    exact absurd he.symm (V'.inCollar_ne_outCollar _ _)

/-- Points of middles which meet in the gluing are on one seam. -/
theorem exists_seam_of_meet (hgl : BordismB.IsGluing V V' X j₁ j₂) {a : Fin M.count}
    {x : (M.sheet a).carrier} {a' : Fin M'.count} {x' : (M'.sheet a').carrier}
    (he : j₁ (M.band a (x, 0)) = j₂ (M'.band a' (x', 0))) :
    ∃ l z, sigmaRim M (.inr l) (halfLineMk 0, z) = ⟨a, x⟩ ∧
      sigmaRim M' (.inl l) (halfLineMk 0, z) = ⟨a', x'⟩ := by
  obtain ⟨y, hy, hy'⟩ := (hgl.eq_iff _ _).1 he
  obtain ⟨l, z, hl, rfl⟩ := exists_seam_of_band_out hy
  obtain ⟨l', z', hl', hann⟩ := exists_seam_of_band_in hy'
  obtain ⟨el, ez⟩ := Prod.mk.inj (Q.injective (a₁ := (l, (z, (0 : ℝ))))
    (a₂ := (l', (z', (0 : ℝ)))) hann)
  subst el
  obtain rfl := (Prod.mk.inj ez).1
  exact ⟨l, z, hl, hl'⟩

variable {σ₁ : Fin M.count → Fin N.count}
  {φ₁ : ∀ a, (M.sheet a).carrier → (N.sheet (σ₁ a)).carrier}
  {σ₂ : Fin M'.count → Fin N.count}
  {φ₂ : ∀ a, (M'.sheet a).carrier → (N.sheet (σ₂ a)).carrier}

/-- A seam is one circle inside the glued sheets. -/
theorem seam_point (hgl : BordismB.IsGluing V V' X j₁ j₂)
    (h : IsGluedModel M M' N (fun p => ⟨σ₁ p.1, φ₁ p.1 p.2⟩) (fun p => ⟨σ₂ p.1, φ₂ p.1 p.2⟩)
      j₁ j₂) (l : Fin Q.count) (z : Circle) :
    (⟨σ₁ (M.owner (.inr l)), φ₁ _ (M.rim (.inr l) (halfLineMk 0, z))⟩ :
        Σ i, (N.sheet i).carrier) =
      ⟨σ₂ (M'.owner (.inl l)), φ₂ _ (M'.rim (.inl l) (halfLineMk 0, z))⟩ ∧
      φ₁ _ (M.rim (.inr l) (halfLineMk 0, z)) ∈
        (𝓡∂ 2).interior (N.sheet (σ₁ (M.owner (.inr l)))).carrier := by
  obtain ⟨δ, hδ, hchart⟩ := exists_seamChart hgl h
  obtain ⟨i, b, hb⟩ := hchart l
  have h1 : (⟨i, b (0, z)⟩ : Σ i, (N.sheet i).carrier) =
      ⟨σ₁ (M.owner (.inr l)), φ₁ _ (M.rim (.inr l) (halfLineMk 0, z))⟩ := by
    refine (hb.eq_left 0 z le_rfl).trans ?_
    rw [neg_zero]
    rfl
  refine ⟨h1.symm.trans (hb.eq_right 0 z le_rfl), ?_⟩
  have hint : b (0, z) ∈ (𝓡∂ 2).interior (N.sheet i).carrier :=
    ((hb.isLocalDiffeomorphAt 0 z (by simpa using hδ)).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 h1
  exact eq_of_heq e ▸ hint

/-- **The pieces of a glued sheet.**  The sheets of the two models in it, with their networks,
and the circles of the common end in it; `u₁` and `u₂` compare the pieces with the sheets. -/
theorem exists_modelPieces (hgl : BordismB.IsGluing V V' X j₁ j₂)
    (h : IsGluedModel M M' N (fun p => ⟨σ₁ p.1, φ₁ p.1 p.2⟩) (fun p => ⟨σ₂ p.1, φ₂ p.1 p.2⟩)
      j₁ j₂)
    (halg : (∀ a, N.algebra (σ₁ a) = M.algebra a) ∧ ∀ a, N.algebra (σ₂ a) = M'.algebra a)
    (hdiff : (∀ a x, (∀ l z, sigmaRim M (.inr l) (halfLineMk 0, z) ≠ ⟨a, x⟩) →
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ₁ a) x) ∧
      ∀ a x, (∀ l z, sigmaRim M' (.inl l) (halfLineMk 0, z) ≠ ⟨a, x⟩) →
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ₂ a) x)
    {D₁ : ∀ a, Double (M.sheet a)} {N₁ : ∀ a, Network (M.sheet a)}
    (h₁ : ∀ a, (N₁ a).IsFRS (D₁ a)) {D₂ : ∀ a, Double (M'.sheet a)}
    {N₂ : ∀ a, Network (M'.sheet a)} (h₂ : ∀ a, (N₂ a).IsFRS (D₂ a)) (i : Fin N.count) :
    ∃ (hseam : ∀ l : {l // σ₁ (M.owner (.inr l)) = i}, σ₂ (M'.owner (.inl l.1)) = i)
      (S : SeamPieces (N.sheet i)) (e : {a // σ₁ a = i} ⊕ {a // σ₂ a = i} ≃ S.Index)
      (c : {l // σ₁ (M.owner (.inr l)) = i} ≃ S.Seam)
      (u₁ : ∀ a, (S.sheet (e (.inl a))).carrier ≃ₜ (M.sheet a.1).carrier)
      (u₂ : ∀ a, (S.sheet (e (.inr a))).carrier ≃ₜ (M'.sheet a.1).carrier),
      ((∀ a x, (⟨i, S.union.map _ x⟩ : Σ i, (N.sheet i).carrier) = ⟨σ₁ a.1, φ₁ a.1 (u₁ a x)⟩) ∧
        ∀ a x, (⟨i, S.union.map _ x⟩ : Σ i, (N.sheet i).carrier) = ⟨σ₂ a.1, φ₂ a.1 (u₂ a x)⟩) ∧
      ((∀ a x r, N.band i (S.union.map _ x, r) = j₁ (M.band a.1 (u₁ a x, r))) ∧
        ∀ a x r, N.band i (S.union.map _ x, r) = j₂ (M'.band a.1 (u₂ a x, r))) ∧
      ((∀ l z, (⟨S.union.own (c l) false, S.union.rim (c l) false z⟩ :
            Σ p, (S.sheet p).carrier) =
          ⟨e (.inl ⟨_, l.2⟩), (u₁ _).symm (M.rim (.inr l.1) (halfLineMk 0, z))⟩) ∧
        ∀ l z, (⟨S.union.own (c l) true, S.union.rim (c l) true z⟩ :
            Σ p, (S.sheet p).carrier) =
          ⟨e (.inr ⟨_, hseam l⟩), (u₂ _).symm (M'.rim (.inl l.1) (halfLineMk 0, z))⟩) ∧
      (∀ a {P₀ Q₀ : BordismB.ClosedOrientedManifold 2} {W : BordismB P₀ Q₀}
          (Ψ : (M.sheet a.1).carrier × ℝ → W.carrier),
          placedFigure (fun q => Ψ (u₁ a q.1, q.2)) (S.double (e (.inl a))).height
              (S.net (e (.inl a))) =
            placedFigure Ψ (D₁ a.1).height (N₁ a.1)) ∧
      ∀ a {P₀ Q₀ : BordismB.ClosedOrientedManifold 2} {W : BordismB P₀ Q₀}
          (Ψ : (M'.sheet a.1).carrier × ℝ → W.carrier),
          placedFigure (fun q => Ψ (u₂ a q.1, q.2)) (S.double (e (.inr a))).height
              (S.net (e (.inr a))) =
            placedFigure Ψ (D₂ a.1).height (N₂ a.1) := by
  classical
  have hseam : ∀ l : {l // σ₁ (M.owner (.inr l)) = i}, σ₂ (M'.owner (.inl l.1)) = i := fun l =>
    (congrArg Sigma.fst (seam_point hgl h l.1 1).1).symm.trans l.2
  choose ψ₁ hψ₁ hb₁ hsm₁ hor₁ hld₁ using fun a : {a // σ₁ a = i} =>
    exists_pieceMap M N hgl.contMDiff_left hgl.injective_mfderiv_left
      (fun w hw => preservesAt_left_of_interior hgl hw) h.continuous_left
      (fun a x r => h.band_left ⟨a, x⟩ r) a.2
  choose ψ₂ hψ₂ hb₂ hsm₂ hor₂ hld₂ using fun a : {a // σ₂ a = i} =>
    exists_pieceMap M' N hgl.contMDiff_right hgl.injective_mfderiv_right
      (fun w hw => preservesAt_right_of_interior hgl hw) h.continuous_right
      (fun a x r => h.band_right ⟨a, x⟩ r) a.2
  let ι := {a // σ₁ a = i} ⊕ {a // σ₂ a = i}
  let alg : ι → WallAlgebra θ := Sum.elim (fun a => M.algebra a.1) fun a => M'.algebra a.1
  let sheet : ∀ p : ι, WorldSheet k (alg p).obj := fun p => match p with
    | .inl a => M.sheet a.1
    | .inr a => M'.sheet a.1
  let map : ∀ p, (sheet p).carrier → (N.sheet i).carrier := fun p => match p with
    | .inl a => ψ₁ a
    | .inr a => ψ₂ a
  let own : {l // σ₁ (M.owner (.inr l)) = i} → Bool → ι := fun l s => match s with
    | false => .inl ⟨_, l.2⟩
    | true => .inr ⟨_, hseam l⟩
  let rim : ∀ l s, Circle → (sheet (own l s)).carrier := fun l s => match s with
    | false => fun z => M.rim (.inr l.1) (halfLineMk 0, z)
    | true => fun z => M'.rim (.inl l.1) (halfLineMk 0, z)
  -- equalities of points of the pieces and of the models
  have toι₁ : ∀ {a : {a // σ₁ a = i}} {x} {a' : Fin M.count} (h' : σ₁ a' = i) {x'},
      (⟨a', x'⟩ : Σ a, (M.sheet a).carrier) = ⟨a.1, x⟩ →
        (⟨.inl ⟨a', h'⟩, x'⟩ : Σ p, (sheet p).carrier) = ⟨.inl a, x⟩ := by
    intro a x a' h' x' e
    cases e
    rfl
  have toι₂ : ∀ {a : {a // σ₂ a = i}} {x} {a' : Fin M'.count} (h' : σ₂ a' = i) {x'},
      (⟨a', x'⟩ : Σ a, (M'.sheet a).carrier) = ⟨a.1, x⟩ →
        (⟨.inr ⟨a', h'⟩, x'⟩ : Σ p, (sheet p).carrier) = ⟨.inr a, x⟩ := by
    intro a x a' h' x' e
    cases e
    rfl
  have ofι₁ : ∀ {a a' : {a // σ₁ a = i}} {x x'},
      (⟨.inl a', x'⟩ : Σ p, (sheet p).carrier) = ⟨.inl a, x⟩ →
        (⟨a'.1, x'⟩ : Σ a, (M.sheet a).carrier) = ⟨a.1, x⟩ := by
    intro a a' x x' e
    cases e
    rfl
  have ofι₂ : ∀ {a a' : {a // σ₂ a = i}} {x x'},
      (⟨.inr a', x'⟩ : Σ p, (sheet p).carrier) = ⟨.inr a, x⟩ →
        (⟨a'.1, x'⟩ : Σ a, (M'.sheet a).carrier) = ⟨a.1, x⟩ := by
    intro a a' x x' e
    cases e
    rfl
  -- off the common circles
  have hoff₁ : ∀ (a : {a // σ₁ a = i}) x,
      (∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠ ⟨.inl a, x⟩) ↔
        ∀ l z, sigmaRim M (.inr l) (halfLineMk 0, z) ≠ ⟨a.1, x⟩ := fun a x => by
    constructor
    · intro hx l z e
      have hl : σ₁ (M.owner (.inr l)) = i := (congrArg σ₁ (congrArg Sigma.fst e)).trans a.2
      exact hx ⟨l, hl⟩ false z (toι₁ hl e)
    · rintro hx l (_ | _) z e
      · exact hx l.1 z (ofι₁ e)
      · exact Sum.inr_ne_inl (congrArg Sigma.fst e)
  have hoff₂ : ∀ (a : {a // σ₂ a = i}) x,
      (∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠ ⟨.inr a, x⟩) ↔
        ∀ l z, sigmaRim M' (.inl l) (halfLineMk 0, z) ≠ ⟨a.1, x⟩ := fun a x => by
    constructor
    · intro hx l z e
      have hl : σ₁ (M.owner (.inr l)) = i :=
        (congrArg Sigma.fst (seam_point hgl h l 1).1).trans
          ((congrArg σ₂ (congrArg Sigma.fst e)).trans a.2)
      exact hx ⟨l, hl⟩ true z (toι₂ (hseam ⟨l, hl⟩) e)
    · rintro hx l (_ | _) z e
      · exact Sum.inl_ne_inr (congrArg Sigma.fst e)
      · exact hx l.1 z (ofι₂ e)
  -- the insertions of the sheet
  have hbd : ∀ (c : Fin P.count ⊕ Fin R.count) (y : (N.sheet i).carrier),
      sigmaRim N c (halfLineMk 0, 1) = ⟨i, y⟩ → ∃ b', (N.sheet i).bdryPt b' = y := by
    intro c y e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    exact ⟨N.port c, (N.bdryPt_port c).trans (eq_of_heq e)⟩
  have hrim : ∀ l s, Continuous (rim l s) ∧ range (rim l s) =
      connectedComponentIn ((𝓡∂ 2).boundary (sheet (own l s)).carrier) (rim l s 1) := by
    rintro l (_ | _)
    · exact ⟨(M.isLocalDiffeomorph_rim _).contMDiff.continuous.comp (Continuous.prodMk_right _),
        range_rim_eq_component M _⟩
    · exact ⟨(M'.isLocalDiffeomorph_rim _).contMDiff.continuous.comp (Continuous.prodMk_right _),
        range_rim_eq_component M' _⟩
  have hrinj : Injective fun p : ({l // σ₁ (M.owner (.inr l)) = i} × Bool) × Circle =>
      (⟨own p.1.1 p.1.2, rim p.1.1 p.1.2 p.2⟩ : Σ p, (sheet p).carrier) := by
    rintro ⟨⟨l, s⟩, z⟩ ⟨⟨l', s'⟩, z'⟩ e
    cases s <;> cases s'
    · obtain ⟨el, ez⟩ := Sigma.mk.inj_iff.1 (M.injective_rim (a₁ := ⟨.inr l.1, (halfLineMk 0, z)⟩)
        (a₂ := ⟨.inr l'.1, (halfLineMk 0, z')⟩) (ofι₁ e))
      rw [Subtype.ext (Sum.inr.inj el), (Prod.mk.inj (eq_of_heq ez)).2]
    · exact absurd (congrArg Sigma.fst e) Sum.inl_ne_inr
    · exact absurd (congrArg Sigma.fst e) Sum.inr_ne_inl
    · obtain ⟨el, ez⟩ := Sigma.mk.inj_iff.1 (M'.injective_rim (a₁ := ⟨.inl l.1, (halfLineMk 0, z)⟩)
        (a₂ := ⟨.inl l'.1, (halfLineMk 0, z')⟩) (ofι₂ e))
      rw [Subtype.ext (Sum.inl.inj el), (Prod.mk.inj (eq_of_heq ez)).2]
  have hkept : ∀ p, IsClosed {x : (sheet p).carrier | x ∈ (𝓡∂ 2).boundary (sheet p).carrier ∧
      ∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠ ⟨p, x⟩} := by
    rintro (a | a)
    · show IsClosed {x : (M.sheet a.1).carrier | x ∈ (𝓡∂ 2).boundary (M.sheet a.1).carrier ∧
        ∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠ ⟨.inl a, x⟩}
      simp_rw [hoff₁ a]
      simpa only [forall_mem_range] using isClosed_boundary_off M a.1 (range Sum.inr)
    · show IsClosed {x : (M'.sheet a.1).carrier | x ∈ (𝓡∂ 2).boundary (M'.sheet a.1).carrier ∧
        ∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠ ⟨.inr a, x⟩}
      simp_rw [hoff₂ a]
      simpa only [forall_mem_range] using isClosed_boundary_off M' a.1 (range Sum.inl)
  have hloc : ∀ p x, (∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠ ⟨p, x⟩) →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (map p) x := by
    rintro (a | a) x hx
    exacts [hld₁ a x (hdiff.1 _ x ((hoff₁ a x).1 hx)), hld₂ a x (hdiff.2 _ x ((hoff₂ a x).1 hx))]
  have hpt : ∀ l s z, (⟨i, map (own l s) (rim l s z)⟩ : Σ i, (N.sheet i).carrier) =
      ⟨σ₁ (M.owner (.inr l.1)), φ₁ _ (M.rim (.inr l.1) (halfLineMk 0, z))⟩ := by
    rintro l (_ | _) z
    exacts [hψ₁ ⟨_, l.2⟩ _, (hψ₂ ⟨_, hseam l⟩ _).trans (seam_point hgl h l.1 z).1.symm]
  have hmove : ∀ {j : Fin N.count} {y : (N.sheet i).carrier} {y' : (N.sheet j).carrier},
      (⟨i, y⟩ : Σ i, (N.sheet i).carrier) = ⟨j, y'⟩ →
        y' ∈ (𝓡∂ 2).interior (N.sheet j).carrier → y ∈ (𝓡∂ 2).interior (N.sheet i).carrier := by
    intro j y y' e hy
    cases e
    exact hy
  have hsame : ∀ {y y' : (N.sheet i).carrier},
      (⟨i, y⟩ : Σ i, (N.sheet i).carrier) = ⟨i, y'⟩ → y = y' := by
    intro y y' e
    cases e
    rfl
  have hmeet : ∀ l z, map (own l false) (rim l false z) = map (own l true) (rim l true z) ∧
      ∀ s, map (own l s) (rim l s z) ∈ (𝓡∂ 2).interior (N.sheet i).carrier := fun l z =>
    ⟨hsame ((hpt l false z).trans (hpt l true z).symm),
      fun s => hmove (hpt l s z) (seam_point hgl h l.1 z).2⟩
  have hcases : ∀ p q : Σ p, (sheet p).carrier, map p.1 p.2 = map q.1 q.2 → p = q ∨
      ∃ l s z, p = ⟨own l s, rim l s z⟩ ∧ q = ⟨own l (!s), rim l (!s) z⟩ := by
    rintro ⟨a | a, x⟩ ⟨a' | a', x'⟩ e
    · refine Or.inl (toι₁ a.2 ?_)
      exact congrArg
        (fun p : Σ a, (M.sheet a).carrier × ℝ => (⟨p.1, p.2.1⟩ : Σ a, (M.sheet a).carrier))
        (M.injective_band (a₁ := ⟨a.1, (x, 0)⟩) (a₂ := ⟨a'.1, (x', 0)⟩) (hgl.injective_left
          (((hb₁ a x 0).symm.trans (congrArg (fun y => N.band i (y, (0 : ℝ))) e)).trans
            (hb₁ a' x' 0))))
    · obtain ⟨l, z, h1, h2⟩ := exists_seam_of_meet hgl (((hb₁ a x 0).symm.trans
        (congrArg (fun y => N.band i (y, (0 : ℝ))) e)).trans (hb₂ a' x' 0))
      have hl : σ₁ (M.owner (.inr l)) = i := (congrArg σ₁ (congrArg Sigma.fst h1)).trans a.2
      exact Or.inr ⟨⟨l, hl⟩, false, z, (toι₁ hl h1).symm, (toι₂ (hseam ⟨l, hl⟩) h2).symm⟩
    · obtain ⟨l, z, h1, h2⟩ := exists_seam_of_meet hgl (((hb₁ a' x' 0).symm.trans
        (congrArg (fun y => N.band i (y, (0 : ℝ))) e.symm)).trans (hb₂ a x 0))
      have hl : σ₁ (M.owner (.inr l)) = i := (congrArg σ₁ (congrArg Sigma.fst h1)).trans a'.2
      exact Or.inr ⟨⟨l, hl⟩, true, z, (toι₂ (hseam ⟨l, hl⟩) h2).symm, (toι₁ hl h1).symm⟩
    · refine Or.inl (toι₂ a.2 ?_)
      exact congrArg
        (fun p : Σ a, (M'.sheet a).carrier × ℝ => (⟨p.1, p.2.1⟩ : Σ a, (M'.sheet a).carrier))
        (M'.injective_band (a₁ := ⟨a.1, (x, 0)⟩) (a₂ := ⟨a'.1, (x', 0)⟩) (hgl.injective_right
          (((hb₂ a x 0).symm.trans (congrArg (fun y => N.band i (y, (0 : ℝ))) e)).trans
            (hb₂ a' x' 0))))
  have hcover : ∀ y, ∃ p x, map p x = y := fun y => by
    rcases (Set.ext_iff.1 h.cover ⟨i, y⟩).2 trivial with ⟨⟨a, x⟩, e⟩ | ⟨⟨a, x⟩, e⟩
    · exact ⟨.inl ⟨a, congrArg Sigma.fst e⟩, x,
        eq_of_heq (Sigma.mk.inj_iff.1 ((hψ₁ ⟨a, congrArg Sigma.fst e⟩ x).trans e)).2⟩
    · exact ⟨.inr ⟨a, congrArg Sigma.fst e⟩, x,
        eq_of_heq (Sigma.mk.inj_iff.1 ((hψ₂ ⟨a, congrArg Sigma.fst e⟩ x).trans e)).2⟩
  let port : ∀ l s, (sheet (own l s)).Bdry := fun l s => match s with
    | false => M.port (.inr l.1)
    | true => M'.port (.inl l.1)
  have hport : ∀ l s, (sheet (own l s)).bdryPt (port l s) = rim l s 1 := by
    rintro l (_ | _)
    exacts [M.bdryPt_port _, M'.bdryPt_port _]
  have hports : ∀ p b, (sheet p).bdryPt b ∈
        {x : (sheet p).carrier | x ∈ (𝓡∂ 2).boundary (sheet p).carrier ∧
          ∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠ ⟨p, x⟩} ∨
      ∃ l s, (⟨own l s, port l s⟩ : Σ p, (sheet p).Bdry) = ⟨p, b⟩ := by
    rintro (a | a) b
    · obtain ⟨l | l, hp, hr⟩ := exists_port_rim M a.1 b
      · exact Or.inl ⟨(M.sheet a.1).bdryPt_boundary b, (hoff₁ a _).2 fun l' z e' =>
          sigmaRim_ne M Sum.inr_ne_inl _ _ (e'.trans hr.symm)⟩
      · refine Or.inr ⟨⟨l, (congrArg σ₁ (congrArg Sigma.fst hp)).trans a.2⟩, false, ?_⟩
        obtain ⟨a, ha⟩ := a
        cases hp
        rfl
    · obtain ⟨l | l, hp, hr⟩ := exists_port_rim M' a.1 b
      · refine Or.inr ⟨⟨l, (congrArg Sigma.fst (seam_point hgl h l 1).1).trans
          ((congrArg σ₂ (congrArg Sigma.fst hp)).trans a.2)⟩, true, ?_⟩
        obtain ⟨a, ha⟩ := a
        cases hp
        rfl
      · exact Or.inl ⟨(M'.sheet a.1).bdryPt_boundary b, (hoff₂ a _).2 fun l' z e' =>
          sigmaRim_ne M' Sum.inl_ne_inr _ _ (e'.trans hr.symm)⟩
  have hins : ∀ p b, (∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠
      ⟨p, (sheet p).bdryPt b⟩) →
        ∃ b', (N.sheet i).bdryPt b' = map p ((sheet p).bdryPt b) := by
    rintro (a | a) b hb
    · obtain ⟨l | l, -, hr⟩ := exists_port_rim M a.1 b
      · exact hbd (.inl l) _ (((h.rim_in l _).trans (congrArg (fun p : Σ a, (M.sheet a).carrier =>
          (⟨σ₁ p.1, φ₁ p.1 p.2⟩ : Σ i, (N.sheet i).carrier)) hr)).trans (hψ₁ a _).symm)
      · exact absurd hr ((hoff₁ a _).1 hb l 1)
    · obtain ⟨l | l, -, hr⟩ := exists_port_rim M' a.1 b
      · exact absurd hr ((hoff₂ a _).1 hb l 1)
      · exact hbd (.inr l) _ (((h.rim_out l _).trans (congrArg (fun p : Σ a, (M'.sheet a).carrier =>
          (⟨σ₂ p.1, φ₂ p.1 p.2⟩ : Σ i, (N.sheet i).carrier)) hr)).trans (hψ₂ a _).symm)
  have hins' : ∀ b', ∃ p b, (∀ l s z, (⟨own l s, rim l s z⟩ : Σ p, (sheet p).carrier) ≠
      ⟨p, (sheet p).bdryPt b⟩) ∧ (N.sheet i).bdryPt b' = map p ((sheet p).bdryPt b) := by
    intro b'
    obtain ⟨c, e⟩ := N.exists_port i b'
    have e' : sigmaRim N c (halfLineMk 0, 1) = ⟨i, (N.sheet i).bdryPt b'⟩ := by
      cases e
      exact congrArg (Sigma.mk _) (N.bdryPt_port c).symm
    rcases c with l | l
    · have hr := (h.rim_in l _).symm.trans e'
      refine ⟨.inl ⟨_, congrArg Sigma.fst hr⟩, M.port (.inl l), ?_, ?_⟩
      · exact (hoff₁ ⟨_, congrArg Sigma.fst hr⟩ _).2 fun l' z e' => sigmaRim_ne M Sum.inr_ne_inl _ _
          (e'.trans (congrArg (Sigma.mk _) (M.bdryPt_port (.inl l))))
      · refine eq_of_heq (Sigma.mk.inj_iff.1 (hr.symm.trans ?_)).2
        rw [show (sheet (.inl ⟨_, congrArg Sigma.fst hr⟩)).bdryPt (M.port (.inl l)) =
          M.rim (.inl l) (halfLineMk 0, 1) from M.bdryPt_port _]
        exact (hψ₁ ⟨_, congrArg Sigma.fst hr⟩ _).symm
    · have hr := (h.rim_out l _).symm.trans e'
      refine ⟨.inr ⟨_, congrArg Sigma.fst hr⟩, M'.port (.inr l), ?_, ?_⟩
      · exact (hoff₂ ⟨_, congrArg Sigma.fst hr⟩ _).2 fun l' z e' =>
          sigmaRim_ne M' Sum.inl_ne_inr _ _
            (e'.trans (congrArg (Sigma.mk _) (M'.bdryPt_port (.inr l))))
      · refine eq_of_heq (Sigma.mk.inj_iff.1 (hr.symm.trans ?_)).2
        rw [show (sheet (.inr ⟨_, congrArg Sigma.fst hr⟩)).bdryPt (M'.port (.inr l)) =
          M'.rim (.inr l) (halfLineMk 0, 1) from M'.bdryPt_port _]
        exact (hψ₂ ⟨_, congrArg Sigma.fst hr⟩ _).symm
  obtain ⟨S, e, c, u, hmap, hr, hfig⟩ := exists_seamPieces (N.isWallSheet i) alg
    (fun p => p.rec (fun a => (halg.1 a.1).symm.trans (congrArg N.algebra a.2))
      fun a => (halg.2 a.1).symm.trans (congrArg N.algebra a.2))
    sheet (fun p => p.rec (fun a => M.isWallSheet a.1) fun a => M'.isWallSheet a.1)
    (fun p => match p with | .inl a => D₁ a.1 | .inr a => D₂ a.1)
    (fun p => match p with | .inl a => N₁ a.1 | .inr a => N₂ a.1)
    (fun p => p.rec (fun a => h₁ a.1) fun a => h₂ a.1) map own
    (fun l => Sum.inl_ne_inr) rim hrim hrinj hkept
    (fun p => p.rec (fun a => hsm₁ a) fun a => hsm₂ a)
    (fun p => p.rec (fun a => hor₁ a) fun a => hor₂ a) hloc hmeet hcases hcover port hport hports
    hins hins'
  refine ⟨hseam, S, e, c, fun a => u (.inl a), fun a => u (.inr a),
    ⟨fun a x => ?_, fun a x => ?_⟩, ⟨fun a x r => ?_, fun a x r => ?_⟩,
    ⟨fun l z => hr l false z, fun l z => hr l true z⟩,
    fun a P₀ Q₀ W Ψ => hfig (.inl a) Ψ, fun a P₀ Q₀ W Ψ => hfig (.inr a) Ψ⟩
  · rw [hmap]
    exact hψ₁ a _
  · rw [hmap]
    exact hψ₂ a _
  · rw [hmap]
    exact hb₁ a _ r
  · rw [hmap]
    exact hb₂ a _ r

end FieldTheoryResults.RTDefect

end
