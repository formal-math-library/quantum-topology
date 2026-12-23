/-
Classes whose shapes are made of two balls over the halves of the source are mapping cylinders.
-/
import Canon.Lemmas.BordismPresentation.Model.HalvesProduct
import Canon.Lemmas.BordismPresentation.Model.Proofs.CylinderOfHomeomorph

/-!
# Mapping cylinders from halves

Let the source `S` of a class of bordisms between bordisms of surfaces be made of two discs
meeting in arcs between the ends, and let a shape of the class be made of two balls meeting in
squares, with the source and the two sides distributed over them as over `[0, 1] × S`.  Then the
shape is `[0, 1] × S` relative to the source and the sides, and the class is that of a mapping
cylinder, and the map of the target to the source is, up to isotopy keeping the ends, one which
carries to the halves the points of the target lying in the two balls.

## Main definitions

* `BordismPresentation.Model.CellShape.sides`: the two sides of a shape as one map.

## Main results

* `BordismPresentation.Model.exists_isotopic_ofDiffeo_of_halves`: the criterion.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Manifold Topology BordismB BordismB.TwoBordism BallCut

noncomputable section

namespace BordismPresentation.Model

variable {M N : ClosedOrientedManifold 1} {S T : BordismB M N}

/-- The two sides of a shape as one map. -/
def CellShape.sides (Q : CellShape S T) (c : Icc (0 : ℝ) 1 × (M.carrier ⊕ N.carrier)) :
    Q.carrier :=
  Sum.elim (fun x => Q.inSide (c.1, x)) (fun y => Q.outSide (c.1, y)) c.2

/-- The source of a bordism between bordisms meets the sides at height `0` only. -/
theorem src_eq_sides_iff (W : TwoBordism S T) (p : S.carrier) (u : Icc (0 : ℝ) 1)
    (z : M.carrier ⊕ N.carrier) :
    (shapeOf W).src p = (shapeOf W).sides (u, z) ↔
      u = (0 : I) ∧ p = endsCollar S (halfLineMk 0, z) := by
  have h0 : ∀ {ε : ℝ}, 0 < ε → (halfLineMk 0).1 0 < ε := fun hε => by
    simpa [halfLineMk] using hε
  rcases z with x | x
  · constructor
    · intro e
      obtain ⟨ε, hε, k⟩ := W.forget.exists_of_inCollar_eq_sourceCollar_zero
      obtain ⟨y, hc, hp⟩ := k _ _ p (h0 hε) e.symm
      have hc' := (cylinderDiffeomorph M).symm.injective (hc.trans (cylinderInCollar_zero y))
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hc'
      exact ⟨h₁, hp.trans (congrArg (fun x => endsCollar S (halfLineMk 0, Sum.inl x)) h₂.symm :)⟩
    · rintro ⟨rfl, rfl⟩
      obtain ⟨ε, hε, k⟩ := W.exists_sourceCollar_inCollar
      refine (k _ _ x (h0 hε) (h0 hε)).trans ?_
      exact congrArg (fun c => W.inCollar (halfLineMk 0, c)) (cylinderInCollar_zero x)
  · constructor
    · intro e
      obtain ⟨ε, hε, k⟩ := W.forget.exists_of_outCollar_eq_sourceCollar_zero
      obtain ⟨y, hc, hp⟩ := k _ _ p (h0 hε) e.symm
      have hc' := (cylinderDiffeomorph N).symm.injective (hc.trans (cylinderInCollar_zero y))
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hc'
      exact ⟨h₁, hp.trans (congrArg (fun x => endsCollar S (halfLineMk 0, Sum.inr x)) h₂.symm :)⟩
    · rintro ⟨rfl, rfl⟩
      obtain ⟨ε, hε, k⟩ := W.exists_sourceCollar_outCollar
      refine (k _ _ x (h0 hε) (h0 hε)).trans ?_
      exact congrArg (fun c => W.outCollar (halfLineMk 0, c)) (cylinderInCollar_zero x)

/-- The sides of a bordism between bordisms are embedded. -/
theorem sides_injective (W : TwoBordism S T) : Injective (shapeOf W).sides := by
  rintro ⟨u, x | x⟩ ⟨v, y | y⟩ e
  · have := (cylinderDiffeomorph M).symm.injective (congrArg Prod.snd (W.injective_inCollar e))
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 this
    rfl
  · exact absurd e fun e' =>
      Set.disjoint_left.1 W.disjoint_range_inCollar_outCollar (mem_range_self _) ⟨_, e'.symm⟩
  · exact absurd e fun e' =>
      Set.disjoint_left.1 W.disjoint_range_inCollar_outCollar (mem_range_self _) ⟨_, e'⟩
  · have := (cylinderDiffeomorph N).symm.injective (congrArg Prod.snd (W.injective_outCollar e))
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 this
    rfl

/-- The sides of a bordism between bordisms are continuous. -/
theorem continuous_sides (W : TwoBordism S T) : Continuous (shapeOf W).sides := by
  have h : (shapeOf W).sides = Sum.elim
      (fun c => W.inCollar (halfLineMk 0, (cylinderDiffeomorph M).symm c))
      (fun c => W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm c)) ∘
      (Homeomorph.prodSumDistrib (X := Icc (0 : ℝ) 1) (Y := M.carrier) (Z := N.carrier)) := by
    funext ⟨u, z⟩
    cases z <;> rfl
  rw [h]
  exact ((continuous_faceMap W).comp continuous_inr).comp (Homeomorph.continuous _)

/-- **A class with a shape made of two halves is a mapping cylinder.**  The halves `X' b` of the
source are discs meeting in the arcs `e k` with ends on the ends of `S`; the halves `Z' b` of the
shape are balls meeting in the squares `R k`; source and sides respect halves and lie on the
spheres, and over each arc on the rim of its square.  The inverse of the isomorphism is isotopic,
keeping the ends, to a map `g` which carries the points of the target in `Z' b` into `X' b`. -/
theorem exists_isotopic_ofDiffeo_of_halves {a : Class S T} {Q : CellShape S T} (ha : HasShape a Q)
    {κ : Type*} [Finite κ] (X' : Bool → Set S.carrier) (e : κ → Set S.carrier)
    (Z' Sph : Bool → Set Q.carrier) (R C : κ → Set Q.carrier)
    (hXcover : X' true ∪ X' false = univ) (hXmeet : X' true ∩ X' false = ⋃ k, e k)
    (hX : ∀ b, IsBallPair ℂ (X' b)
      ((range fun z => endsCollar S (halfLineMk 0, z)) ∪ X' (!b)))
    (he : ∀ k, IsBallPair ℝ (e k) (range fun z => endsCollar S (halfLineMk 0, z)))
    (hZcover : Z' true ∪ Z' false = univ) (hZmeet : Z' true ∩ Z' false = ⋃ k, R k)
    (hRdisj : Pairwise fun j k => Disjoint (R j) (R k))
    (hZ : ∀ b, IsBallPair (EuclideanSpace ℝ (Fin 3)) (Z' b) (Sph b))
    (hR : ∀ k, IsBallPair ℂ (R k) (C k)) (hRS : ∀ b k, R k ⊆ Sph b)
    (hsrc : ∀ b x, Q.src x ∈ Z' b ↔ x ∈ X' b)
    (hsides : ∀ b u z, Q.sides (u, z) ∈ Z' b ↔ endsCollar S (halfLineMk 0, z) ∈ X' b)
    (hsrcS : ∀ b, ∀ x ∈ X' b, Q.src x ∈ Sph b)
    (hsidesS : ∀ b u z, endsCollar S (halfLineMk 0, z) ∈ X' b → Q.sides (u, z) ∈ Sph b)
    (hsrcR : ∀ k, ∀ x ∈ e k, Q.src x ∈ R k ∩ C k)
    (hsidesR : ∀ k u z, endsCollar S (halfLineMk 0, z) ∈ e k → Q.sides (u, z) ∈ R k ∩ C k) :
    ∃ (p : CollarDiffeo S T) (g : T.carrier → S.carrier), a = Class.ofDiffeo p ∧
      IsotopicToInverse g p ∧ ∀ b q, g q ∈ X' b ↔ Q.tgt q ∈ Z' b := by
  classical
  obtain ⟨W, rfl, h, hs, ht, hi, ho⟩ := ha
  have : T2Space Q.carrier := h.symm.isEmbedding.t2Space
  have hside : ∀ c, h ((shapeOf W).sides c) = Q.sides c := by
    rintro ⟨u, x | x⟩
    exacts [hi (u, x), ho (u, x)]
  -- bottom and sides, in the product and in the shape
  let π : S.carrier ⊕ (Icc (0 : ℝ) 1 × (M.carrier ⊕ N.carrier)) → I × S.carrier :=
    Sum.elim (fun x => (0, x)) fun c => (c.1, endsCollar S (halfLineMk 0, c.2))
  let P : S.carrier ⊕ (Icc (0 : ℝ) 1 × (M.carrier ⊕ N.carrier)) → Q.carrier :=
    Sum.elim Q.src Q.sides
  have hendc : Continuous fun z => endsCollar S (halfLineMk 0, z) :=
    (isOpenEmbedding_endsCollar S).continuous.comp (continuous_const.prodMk continuous_id)
  have hendi : Injective fun z => endsCollar S (halfLineMk 0, z) := fun z z' e' =>
    congrArg Prod.snd ((isOpenEmbedding_endsCollar S).injective e')
  have hPc : Continuous P := continuous_sumElim.2
    ⟨(h.continuous.comp ((continuous_faceMap W).comp (continuous_inl.comp continuous_inl))).congr
      hs, (h.continuous.comp (continuous_sides W)).congr hside⟩
  have hπc : Continuous π := continuous_sumElim.2
    ⟨continuous_const.prodMk continuous_id,
      continuous_fst.prodMk (hendc.comp continuous_snd)⟩
  have heq : ∀ x y, π x = π y ↔ P x = P y := by
    have hmix : ∀ x c, π (.inl x) = π (.inr c) ↔ P (.inl x) = P (.inr c) := fun x c => by
      show ((0 : I), x) = (c.1, endsCollar S (halfLineMk 0, c.2)) ↔ Q.src x = Q.sides c
      rw [Prod.mk.injEq]
      refine (and_congr_left' eq_comm).trans ((src_eq_sides_iff W x c.1 c.2).symm.trans
        ⟨fun e' => (hs x).symm.trans ((congrArg h e').trans (hside c)),
          fun e' => h.injective ((hs x).trans (e'.trans (hside c).symm))⟩)
    rintro (x | c) (y | d)
    · refine ⟨fun e' => congrArg Q.src (congrArg Prod.snd e' :), fun e' => ?_⟩
      have e'' : h ((shapeOf W).src x) = h ((shapeOf W).src y) :=
        (hs x).trans (e'.trans (hs y).symm)
      exact congrArg (fun x => ((0 : I), x))
        (congrArg Prod.snd (W.injective_sourceCollar (h.injective e'')) :)
    · exact hmix x d
    · exact eq_comm.trans ((hmix y c).trans eq_comm)
    · refine ⟨fun e' => ?_, fun e' => ?_⟩
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
        exact congrArg Q.sides (Prod.ext e₁ (hendi e₂))
      · obtain rfl : c = d := sides_injective W (h.injective
          ((hside c).trans (e'.trans (hside d).symm)))
        rfl
  obtain ⟨φ, hφ⟩ := exists_homeomorph_range_of_eq_iff hπc hPc heq
  have hD : ∀ p : I × S.carrier,
      (p.1 = 0 ∨ p.2 ∈ range fun z => endsCollar S (halfLineMk 0, z)) ↔ p ∈ range π := by
    refine fun p => ⟨?_, ?_⟩
    · rintro (h' | ⟨z, hz⟩)
      exacts [⟨.inl p.2, Prod.ext h'.symm rfl⟩, ⟨.inr (p.1, z), Prod.ext rfl hz⟩]
    · rintro ⟨x | c, rfl⟩
      exacts [.inl rfl, .inr ⟨c.2, rfl⟩]
  let f : I × S.carrier → Q.carrier := fun p =>
    if hp : p ∈ range π then φ ⟨p, hp⟩ else Q.src p.2
  have hfπ : ∀ x, f (π x) = P x := fun x =>
    (dif_pos (mem_range_self x)).trans (hφ x)
  have hset : {p : I × S.carrier | p.1 = 0 ∨ p.2 ∈ range fun z => endsCollar S (halfLineMk 0, z)} =
      range π := Set.ext hD
  have hfc : ContinuousOn f (range π) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp φ.continuous).congr fun p => by
      simp only [Set.domRestrict_apply, comp_apply, f, dif_pos p.2]
  have hfi : InjOn f (range π) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e'
    rw [hfπ, hfπ] at e'
    exact (heq x y).2 e'
  obtain ⟨H, hH, hHhalf⟩ :=
    exists_homeomorph_prod_of_halves (isCompact_range hendc).isClosed X' e Z' Sph
    R C f (hset ▸ hfc) (hset ▸ hfi) hXcover hXmeet hX he hZcover hZmeet hRdisj hZ hR hRS
    (fun b p hp => by
      obtain ⟨x | c, rfl⟩ := (hD p).1 hp <;> rw [hfπ]
      exacts [hsrc b x, hsides b c.1 c.2])
    (fun b p hp hb => by
      obtain ⟨x | c, rfl⟩ := (hD p).1 hp <;> rw [hfπ]
      exacts [hsrcS b x hb, hsidesS b c.1 c.2 hb])
    (fun k p hp hk => by
      obtain ⟨x | c, rfl⟩ := (hD p).1 hp <;> rw [hfπ]
      exacts [hsrcR k x hk, hsidesR k c.1 c.2 hk])
  have hHπ : ∀ x, H.symm (P x) = π x := fun x => by
    rw [H.symm_apply_eq, hH _ ((hD _).2 (mem_range_self x)), hfπ]
  -- every component of the source meets an end
  have hconn : ∀ p : S.carrier,
      ∃ z, endsCollar S (halfLineMk 0, z) ∈ connectedComponent p := fun p => by
    obtain ⟨b, hb⟩ : ∃ b, p ∈ X' b := by
      rcases (hXcover ▸ mem_univ p : p ∈ X' true ∪ X' false) with hp | hp
      exacts [⟨_, hp⟩, ⟨_, hp⟩]
    have hsub := (hX b).isConnected.isPreconnected.subset_connectedComponent hb
    obtain ⟨y, hy, hy' | hy'⟩ := (hX b).inter_nonempty
    · obtain ⟨z, rfl⟩ := hy'
      exact ⟨z, hsub hy⟩
    · have hy'' : y ∈ X' true ∩ X' false := by
        cases b
        exacts [⟨hy', hy⟩, ⟨hy, hy'⟩]
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hXmeet.subset hy'')
      obtain ⟨_, hx, z, rfl⟩ := (he k).inter_nonempty
      refine ⟨z, hsub ?_⟩
      have hx' := hXmeet.symm.subset (mem_iUnion.2 ⟨k, hx⟩)
      cases b
      exacts [hx'.2, hx'.1]
  obtain ⟨p, hp, hg⟩ := exists_isotopic_ofDiffeo_of_homeomorph hconn (h.trans H.symm)
    (fun p => (congrArg H.symm (hs p)).trans (hHπ (.inl p)))
    (fun c => (congrArg H.symm (hi c)).trans (hHπ (.inr (c.1, .inl c.2))))
    (fun c => (congrArg H.symm (ho c)).trans (hHπ (.inr (c.1, .inr c.2))))
  refine ⟨p, _, hp, hg, fun b q => ?_⟩
  show (H.symm (h ((shapeOf W).tgt q))).2 ∈ X' b ↔ _
  rw [← hHhalf b, H.apply_symm_apply]
  exact iff_of_eq (congrArg (· ∈ Z' b) (ht q))

end BordismPresentation.Model
