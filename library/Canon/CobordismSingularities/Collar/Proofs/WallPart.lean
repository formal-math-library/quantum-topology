import Canon.CobordismSingularities.Collar.Proofs.ProductAlgebra
import Canon.CobordismSingularities.Test.Proofs.Defs

/-!
# The wall of a bordism as the stratum of a product with a link

The part of a framed bordism with free boundary on its wall, with the vectors tangent to it and
the coordinates of their frame other than the last, is a framed bordism of one dimension less,
which is given one label; it is the stratum at the cone points of the product with a link.  It
commutes with the structure maps as the product does.  When the collar is exact, the product is
near the wall the product of this stratum with the cone on the link.

## Main definitions

* `CobordismSingularities.Collar.wallPart ι a GW`: the wall, placed in selected coordinates,
  with the label `a`.

## Main results

* `CobordismSingularities.Collar.mem_linkProduct_iff_cone`: the product near the wall.
* `CobordismSingularities.Collar.linkProduct_cone`: the product with a cone on a link is the cone
  on the product.
-/

open Bundle HigherBord CobordismProgram.Fold CobordismSingularities.Test

noncomputable section

namespace CobordismSingularities.Collar

variable {d m l l' : ℕ} {Z X F : Type} {E : X → Type} {ι L : ℕ → ℕ} {c : ℕ}

/-- The part on the wall of the graph of a bordism of dimension `m + 1`, placed in the
coordinates selected by `ι`: the vectors tangent to the wall, with the first `m` coordinates of
their frame and the label `a`. -/
def wallPart (ι : ℕ → ℕ) (a : Z) (GW : Set (FrGraph m d l)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin m)) (Bundle.Trivial Z (EuclideanSpace ℝ (Fin m))) d l) :=
  {z | ∃ zW ∈ GW, zW.1.1.1 0 = 0 ∧ zW.1.2.1 0 = 0 ∧
    z.1.1 = (push ι zW.1.1.1, zW.1.1.2) ∧ z.1.2 = (push ι zW.1.2.1, zW.1.2.2) ∧
    z.2.proj = a ∧ ∀ q : Fin m, z.2.snd q = frameCoord zW q.castSucc}

variable (ι) (a : Z)

/-- The wall commutes with changes of the parameter. -/
theorem wallPart_preimage (f : Fin (l' + 1) → Fin (l + 1)) (GW : Set (FrGraph m d l)) :
    wallPart ι a (GraphInf.map f ⁻¹' GW) = GraphInf.map f ⁻¹' wallPart ι a GW := by
  ext z
  constructor
  · rintro ⟨zW, hW, h0, hv, h1, h2, h3, h4⟩
    exact ⟨GraphInf.map f zW, hW, h0, hv, congrArg (TotalInf.map f) h1, h2, h3, h4⟩
  · rintro ⟨zW, hW, h0, hv, h1, h2, h3, h4⟩
    have hx : z.1.1.1 = push ι zW.1.1.1 := congrArg (fun y : TotalInf d l => y.1) h1
    have ht : (z.1.1.2.1, ExtSimplex.map f z.1.1.2.2) = zW.1.1.2 :=
      congrArg (fun y : TotalInf d l => y.2) h1
    refine ⟨(((zW.1.1.1, z.1.1.2), zW.1.2), zW.2), ?_, h0, hv, Prod.ext hx rfl, h2, h3, h4⟩
    have : GraphInf.map f (((zW.1.1.1, z.1.1.2), zW.1.2), zW.2) = zW :=
      Prod.ext (Prod.ext (Prod.ext rfl ht) rfl) rfl
    exact this.symm ▸ hW

/-- The wall commutes with cutting down in the times and the parameter. -/
theorem wallPart_inter (GW : Set (FrGraph m d l)) (B : Set ((Fin d → ℝ) × ExtSimplex l)) :
    wallPart ι a (GW ∩ {z | z.1.1.2 ∈ B}) = wallPart ι a GW ∩ {z | z.1.1.2 ∈ B} := by
  ext z
  constructor
  · rintro ⟨zW, ⟨hW, hB⟩, h0, hv, h1, h⟩
    refine ⟨⟨zW, hW, h0, hv, h1, h⟩, ?_⟩
    have ht : z.1.1.2 = zW.1.1.2 := by rw [h1]
    show z.1.1.2 ∈ B
    rw [ht]
    exact hB
  · rintro ⟨⟨zW, hW, h0, hv, h1, h⟩, hB⟩
    refine ⟨zW, ⟨hW, ?_⟩, h0, hv, h1, h⟩
    have ht : z.1.1.2 = zW.1.1.2 := by rw [h1]
    show zW.1.1.2 ∈ B
    rw [← ht]
    exact hB

/-- The wall commutes with unions. -/
theorem wallPart_iUnion {κ : Sort*} (GW : κ → Set (FrGraph m d l)) :
    wallPart ι a (⋃ β, GW β) = ⋃ β, wallPart ι a (GW β) := by
  ext z
  simp only [wallPart, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨zW, ⟨β, hW⟩, h⟩ => ⟨β, zW, hW, h⟩, fun ⟨β, zW, hW, h⟩ => ⟨zW, ⟨β, hW⟩, h⟩⟩

/-- A bordism moved off the wall has an empty wall. -/
theorem wallPart_shift (GW : Set (FrGraph m d l)) :
    wallPart ι a (GraphInf.shift 1 '' GW) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hW, h0, _⟩ =>
    Set.disjoint_left.1 (GraphInf.disjoint_shift_wall GW) hW h0

variable {ι} {a}

/-- The points of a wall vanish at the radial coordinate and at the unused coordinates. -/
theorem eq_zero_of_mem_wallPart (hι : ι.Injective) {GW : Set (FrGraph m d l)}
    {z : GraphInf (EuclideanSpace ℝ (Fin m)) (Bundle.Trivial Z (EuclideanSpace ℝ (Fin m))) d l}
    (hz : z ∈ wallPart ι a GW) {q : ℕ} (hq : q = ι 0 ∨ q ∉ Set.range ι) :
    z.1.1.1 q = 0 ∧ z.1.2.1 q = 0 := by
  obtain ⟨zW, -, h0, hv, h1, h2, -⟩ := hz
  rw [h1, h2]
  rcases hq with rfl | hq
  · exact ⟨(push_apply hι _ 0).trans h0, (push_apply hι _ 0).trans hv⟩
  · exact ⟨push_apply_of_notMem hq _, push_apply_of_notMem hq _⟩

/-- Near the wall of an exact collar, with `ε` its width, the product with a link is the product
of the wall with the cone on the link: a point is the sum of a radial coordinate `r ≥ 0`, a point
of the link and a point of the wall, and a vector likewise with radial component `b`, read in
the frame of the link at the times of the frame of the wall followed by `b`. -/
theorem mem_linkProduct_iff_cone (hι : ι.Injective)
    (h0L : ι 0 ∉ Set.range L) {GW : Set (FrGraph m d l)}
    {ε : (Fin d → ℝ) × ExtSimplex l → ℝ} {B : Set ((Fin d → ℝ) × ExtSimplex l)}
    (hB : GW ⊆ {z | z.1.1.2 ∈ B}) (hpos : ∀ q ∈ B, 0 < ε q)
    (hG : ∀ z : FrGraph m d l, z.1.1.2 ∈ B → z.1.1.1 0 < ε z.1.1.2 →
      (z ∈ GW ↔ 0 ≤ z.1.1.1 0 ∧ z.1.2.1 0 = frameCoord z (Fin.last m) ∧ wallTriple z ∈ GW))
    (GE : Set (GraphInf F E d 0)) (a : Z) {z : GraphInf F E d l}
    (hz : z.1.1.1 (ι 0) < ε z.1.1.2) :
    z ∈ linkProduct ι L c GW GE ↔
      ∃ zS ∈ wallPart ι a GW, ∃ zE ∈ GE, ∃ r b : ℝ, 0 ≤ r ∧
        z.1.1 = (Pi.single (ι 0) r + push L zE.1.1.1 + zS.1.1.1, zS.1.1.2) ∧
        z.1.2 = (Pi.single (ι 0) b + push L zE.1.2.1 + zS.1.2.1, zS.1.2.2) ∧
        zE.1.2.2 = slots c (withLast zS.2.snd b) ∧ z.2 = zE.2 := by
  have hsplit : ∀ (v : ℕ → ℝ) (r : ℝ), v 0 = r →
      push ι v = Pi.single (ι 0) r + push ι (Function.update v 0 0) := fun v r hr => by
    funext q
    rw [push_update hι, Pi.add_apply, Function.update_apply]
    by_cases hq : q = ι 0
    · simp [hq, push_apply hι, hr]
    · simp [hq]
  constructor
  · rintro ⟨zW, hW, zE, hE, h1, h2, h3, h4⟩
    have hr : zW.1.1.1 0 = z.1.1.1 (ι 0) := by
      rw [h1]
      simp [push_apply hι, push_apply_of_notMem h0L]
    have ht : zW.1.1.2 = z.1.1.2 := by rw [h1]
    obtain ⟨hnn, hb, hwall⟩ := (hG zW (hB hW) (by rw [hr, ht]; exact hz)).1 hW
    refine ⟨(((push ι (wallTriple zW).1.1.1, zW.1.1.2), (push ι (wallTriple zW).1.2.1, zW.1.2.2)),
      TotalSpace.mk' _ a (WithLp.toLp 2 fun q => frameCoord zW q.castSucc)),
      ⟨wallTriple zW, hwall, by simp [wallTriple], by simp [wallTriple], rfl, rfl, rfl,
        fun q => ?_⟩, zE, hE, zW.1.1.1 0, zW.1.2.1 0, hnn, ?_, ?_, ?_, h4⟩
    · simp [wallTriple, frameCoord]
    · rw [h1]
      refine Prod.ext ?_ rfl
      show push ι zW.1.1.1 + push L zE.1.1.1 =
        Pi.single (ι 0) (zW.1.1.1 0) + push L zE.1.1.1 + push ι (Function.update zW.1.1.1 0 0)
      rw [hsplit zW.1.1.1 _ rfl]
      abel
    · rw [h2]
      refine Prod.ext ?_ rfl
      show push ι zW.1.2.1 + push L zE.1.2.1 =
        Pi.single (ι 0) (zW.1.2.1 0) + push L zE.1.2.1 + push ι (Function.update zW.1.2.1 0 0)
      rw [hsplit zW.1.2.1 _ rfl]
      abel
    · rw [h3]
      refine congrArg (slots c) (PiLp.ext fun i => ?_)
      refine Fin.lastCases ?_ (fun q => ?_) i
      · rw [withLast_last, hb]
        rfl
      · rw [withLast_castSucc]
        rfl
  · rintro ⟨zS, ⟨zW, hW, h0, hv, hS1, hS2, -, hS4⟩, zE, hE, r, b, hr, h1, h2, h3, h4⟩
    have ht : z.1.1.2 = zW.1.1.2 := by rw [h1, hS1]
    have hp0 : ∀ v : ℕ → ℝ, push L v (ι 0) = 0 := fun v =>
      push_apply_of_notMem h0L v
    have hr' : z.1.1.1 (ι 0) = r := by
      rw [h1, hS1]
      simp [push_apply hι, hp0, h0]
    obtain ⟨-, hw, -⟩ := (hG zW (hB hW) (h0.trans_lt (hpos _ (hB hW)))).1 hW
    have hlast : frameCoord zW (Fin.last m) = 0 := hw.symm.trans hv
    let zN : FrGraph m d l := (((Function.update zW.1.1.1 0 r, zW.1.1.2),
      (Function.update zW.1.2.1 0 b, zW.1.2.2)), TotalSpace.mk' _ PUnit.unit
        (withLast zS.2.snd b))
    have hwall : wallTriple zN = zW := by
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
      · simp [zN, wallTriple, ← h0]
      · simp [zN, wallTriple, ← hv]
      · refine TotalSpace.ext rfl (heq_of_eq (PiLp.ext fun i => ?_))
        show withLast zS.2.snd b i - EuclideanSpace.single (Fin.last m)
          (withLast zS.2.snd b (Fin.last m)) i = frameCoord zW i
        refine Fin.lastCases ?_ (fun q => ?_) i
        · simp [hlast]
        · simp [withLast_castSucc, hS4, Fin.castSucc_ne_last q]
    have hzN : zN ∈ GW := by
      refine (hG zN (show zW.1.1.2 ∈ B from hB hW) ?_).2 ⟨?_, ?_, ?_⟩
      · show Function.update zW.1.1.1 0 r 0 < ε zW.1.1.2
        rw [Function.update_self, ← hr', ← ht]
        exact hz
      · show 0 ≤ Function.update zW.1.1.1 0 r 0
        rwa [Function.update_self]
      · show Function.update zW.1.2.1 0 b 0 = withLast zS.2.snd b (Fin.last m)
        rw [Function.update_self, withLast_last]
      · rw [hwall]
        exact hW
    have hsplit' : ∀ (v : ℕ → ℝ) (t : ℝ), v 0 = 0 →
        push ι (Function.update v 0 t) = Pi.single (ι 0) t + push ι v := fun v t h => by
      rw [hsplit _ t (Function.update_self ..), Function.update_idem]
      congr 2
      rw [← h]
      exact Function.update_eq_self 0 v
    refine ⟨zN, hzN, zE, hE, ?_, ?_, h3, h4⟩
    · rw [h1, hS1]
      refine Prod.ext ?_ rfl
      show Pi.single (ι 0) r + push L zE.1.1.1 + push ι zW.1.1.1 =
        push ι (Function.update zW.1.1.1 0 r) + push L zE.1.1.1
      rw [hsplit' _ _ h0]
      abel
    · rw [h2, hS2]
      refine Prod.ext ?_ rfl
      show Pi.single (ι 0) b + push L zE.1.2.1 + push ι zW.1.2.1 =
        push ι (Function.update zW.1.2.1 0 b) + push L zE.1.2.1
      rw [hsplit' _ _ hv]
      abel

/-- The product of a bordism with the cone, at the coordinate `r₀` and in the coordinates `L₁`,
on a link `Lk` over a stratum `GS` of the link is the cone, at the coordinate `L r₀` and in the
coordinates `L ∘ L₁`, on that link over the product of the bordism with the stratum: the
collars of the lower codimensions of a product are those of the link. -/
theorem linkProduct_cone (hL : L.Injective) {L₁ : ℕ → ℕ} (hL₁ : L₁.Injective) (r₀ : ℕ)
    {X' F' : Type} {E' : X' → Type}
    (GW : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial Z (EuclideanSpace ℝ (Fin (m + 1)))) d l))
    (GS : Set (GraphInf F' E' d 0)) (Lk : X' → Set (GraphInf F E d 0))
    (dir : ℝ → TotalSpace F' E' → Fin d → ℝ) :
    linkProduct ι L c GW {zE | ∃ zS ∈ GS, ∃ zL ∈ Lk zS.2.proj, ∃ r b : ℝ, 0 ≤ r ∧
        zE.1.1 = (Pi.single r₀ r + push L₁ zL.1.1.1 + zS.1.1.1, zS.1.1.2) ∧
        zE.1.2 = (Pi.single r₀ b + push L₁ zL.1.2.1 + zS.1.2.1, zS.1.2.2) ∧
        zL.1.2.2 = dir b zS.2 ∧ zE.2 = zL.2} =
      {z | ∃ zP ∈ linkProduct ι L c GW GS, ∃ zL ∈ Lk zP.2.proj, ∃ r b : ℝ, 0 ≤ r ∧
        z.1.1 = (Pi.single (L r₀) r + push (L ∘ L₁) zL.1.1.1 + zP.1.1.1, zP.1.1.2) ∧
        z.1.2 = (Pi.single (L r₀) b + push (L ∘ L₁) zL.1.2.1 + zP.1.2.1, zP.1.2.2) ∧
        zL.1.2.2 = dir b zP.2 ∧ z.2 = zL.2} := by
  have key : ∀ (t : ℝ) (v w : ℕ → ℝ), push L (Pi.single r₀ t + push L₁ v + w) =
      Pi.single (L r₀) t + push (L ∘ L₁) v + push L w := fun t v w => by
    rw [push_add hL, push_add hL, push_single hL, push_push hL hL₁]
  ext z
  constructor
  · rintro ⟨zW, hW, zE, ⟨zS, hS, zL, hL', r, b, hr, hE1, hE2, hE3, hE4⟩, h1, h2, h3, h4⟩
    refine ⟨(((push ι zW.1.1.1 + push L zS.1.1.1, zW.1.1.2),
      (push ι zW.1.2.1 + push L zS.1.2.1, zW.1.2.2)), zS.2),
      ⟨zW, hW, zS, hS, rfl, rfl, ?_, rfl⟩, zL, hL', r, b, hr, ?_, ?_, hE3, h4.trans hE4⟩
    · rw [← h3, hE2]
    · rw [h1, hE1]
      refine Prod.ext ?_ rfl
      show push ι _ + push L (Pi.single r₀ r + push L₁ _ + _) = _
      rw [key]
      dsimp only
      ac_rfl
    · rw [h2, hE2]
      refine Prod.ext ?_ rfl
      show push ι _ + push L (Pi.single r₀ b + push L₁ _ + _) = _
      rw [key]
      dsimp only
      ac_rfl
  · rintro ⟨zP, ⟨zW, hW, zS, hS, hP1, hP2, hP3, hP4⟩, zL, hL', r, b, hr, h1, h2, h3, h4⟩
    refine ⟨zW, hW, (((Pi.single r₀ r + push L₁ zL.1.1.1 + zS.1.1.1, zS.1.1.2),
      (Pi.single r₀ b + push L₁ zL.1.2.1 + zS.1.2.1, zS.1.2.2)), zL.2),
      ⟨zS, hS, zL, ?_, r, b, hr, rfl, rfl, ?_, rfl⟩, ?_, ?_, hP3, h4⟩
    · rwa [← hP4]
    · rwa [← hP4]
    · rw [h1, hP1]
      refine Prod.ext ?_ rfl
      show _ = push ι _ + push L (Pi.single r₀ r + push L₁ _ + _)
      rw [key]
      dsimp only
      ac_rfl
    · rw [h2, hP2]
      refine Prod.ext ?_ rfl
      show _ = push ι _ + push L (Pi.single r₀ b + push L₁ _ + _)
      rw [key]
      dsimp only
      ac_rfl

end CobordismSingularities.Collar
