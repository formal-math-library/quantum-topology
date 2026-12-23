/-
The orientation and the legs that a refinement inherits.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Subdivision.Pieces

/-!
# Inherited orientations and legs

An orientation of the regions gives one of a refinement: a triangle gets the sign of the triangle
around it times that of the determinant of its coordinates.  The leg at a piece then is the leg at
the edge around it, in the triangle around it.

## Main definitions

* `Geometry.SimplicialComplex.IsInducedOrientation`: the orientation that a refinement inherits.
* `Geometry.SimplicialComplex.apex`: the third point over a piece inside a given triangle.

## Main results

* `Geometry.SimplicialComplex.IsSurfaceRefinement.exists_isInducedOrientation`
* `Geometry.SimplicialComplex.IsSurfaceRefinement.germLeg_apex`
-/

open Set Canon HandleCalculus.Shadow

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T' T : SimplicialComplex ℝ E}

/-- The orientation of a refinement that an orientation induces. -/
def IsInducedOrientation (ε : T.RegionOrientation) (ε' : T'.RegionOrientation) : Prop :=
  ∀ p v : Fin 3 → E, T.IsOrderedFace p → T'.IsOrderedFace v → (∀ j, v j ∈ convexHull ℝ (Set.range p)) →
    ε'.toFun v = ε.toFun p * unitSign (baryDet T p v)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- The points of a triple. -/
theorem range_triple (a b c : E) : Set.range ![a, b, c] = ({a, b, c} : Set E) := by
  ext x
  simp [eq_comm]
  tauto

/-- An ordered face read cyclically. -/
theorem isOrderedFace_rotate {a x y : E} :
    T.IsOrderedFace ![x, y, a] ↔ T.IsOrderedFace ![a, x, y] := by
  have e : ({x, y, a} : Finset E) = {a, x, y} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  simp only [isOrderedFace_triple, e]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩
  · exact ⟨h₂.symm, h₃.symm, h₁, h₄⟩
  · exact ⟨h₃, h₁.symm, h₂.symm, h₄⟩

/-- The third point of the triangle of `T'` over `x y` inside the triangle `u v z`. -/
def apex (T' : SimplicialComplex ℝ E) (x y u v z : E) : E :=
  Classical.epsilon fun a => T'.IsOrderedFace ![a, x, y] ∧ a ∈ convexHull ℝ ({u, v, z} : Set E)

namespace IsSurfaceRefinement

variable (h : IsSurfaceRefinement T' T)

include h

/-- The triangle over a piece inside a given one. -/
theorem apex_spec {x y u v z : E} (hp : IsPiece T' T x y u v) (ht : T.IsOrderedFace ![u, v, z]) :
    T'.IsOrderedFace ![x, y, apex T' x y u v z] ∧
      ∀ j, ![x, y, apex T' x y u v z] j ∈ convexHull ℝ (Set.range ![u, v, z]) := by
  obtain ⟨hf, ha⟩ := Classical.epsilon_spec
    (h.existsUnique_third hp.ne hp.mem_faces ht hp.left_mem hp.right_mem).exists
  have hm : convexHull ℝ ({u, v} : Set E) ⊆ convexHull ℝ ({u, v, z} : Set E) :=
    convexHull_mono (by simp [Set.insert_subset_iff])
  refine ⟨isOrderedFace_rotate.2 hf, fun j => ?_⟩
  rw [range_triple]
  fin_cases j
  exacts [hm hp.left_mem, hm hp.right_mem, ha]

/-- The third point over a piece is unique. -/
theorem eq_apex {x y u v z a : E} (hp : IsPiece T' T x y u v) (ht : T.IsOrderedFace ![u, v, z])
    (hf : T'.IsOrderedFace ![x, y, a]) (ha : a ∈ convexHull ℝ ({u, v, z} : Set E)) :
    a = apex T' x y u v z :=
  (h.existsUnique_third hp.ne hp.mem_faces ht hp.left_mem hp.right_mem).unique
    ⟨isOrderedFace_rotate.1 hf, ha⟩
    ⟨isOrderedFace_rotate.1 (h.apex_spec hp ht).1, range_triple u v z ▸ (h.apex_spec hp ht).2 2⟩

/-- A piece read backwards has the same third points. -/
theorem apex_symm {x y u v z : E} (hp : IsPiece T' T x y u v) (ht : T.IsOrderedFace ![u, v, z]) :
    apex T' y x v u z = apex T' x y u v z := by
  obtain ⟨h₁, h₂, h₃, hf⟩ := isOrderedFace_triple.1 ht
  have ht' : T.IsOrderedFace ![v, u, z] :=
    isOrderedFace_triple.2 ⟨h₁.symm, h₃, h₂, Finset.insert_comm u v {z} ▸ hf⟩
  obtain ⟨g, hg⟩ := h.apex_spec hp.symm ht'
  obtain ⟨g₁, g₂, g₃, gf⟩ := isOrderedFace_triple.1 g
  refine h.eq_apex hp ht
    (isOrderedFace_triple.2 ⟨g₁.symm, g₃, g₂, Finset.insert_comm y x _ ▸ gf⟩) ?_
  rw [Set.insert_comm]
  exact range_triple v u z ▸ hg 2

/-- Two triangles over one edge are told apart by their third points. -/
theorem apex_inj {x y u v z z' : E} (hp : IsPiece T' T x y u v) (ht : T.IsOrderedFace ![u, v, z])
    (ht' : T.IsOrderedFace ![u, v, z']) (e : apex T' x y u v z = apex T' x y u v z') : z = z' := by
  obtain ⟨hf, hm⟩ := h.apex_spec hp ht
  obtain ⟨-, hm'⟩ := h.apex_spec hp ht'
  obtain ⟨h₁, h₂, h₃, hfT⟩ := isOrderedFace_triple.1 ht
  obtain ⟨-, -, -, hfT'⟩ := isOrderedFace_triple.1 ht'
  obtain ⟨g₁, g₂, g₃, hfR⟩ := isOrderedFace_triple.1 hf
  have hu := (h.existsUnique_triangle hfR (by simp [Finset.card_insert_of_notMem, g₁, g₂, g₃])).unique
    (y₁ := {u, v, z}) (y₂ := {u, v, z'})
    ⟨hfT, fun a ha => by
      rw [range_triple] at hm
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl
      exacts [hm 0, hm 1, hm 2]⟩
    ⟨hfT', fun a ha => by
      rw [range_triple, ← e] at hm'
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl
      exacts [hm' 0, hm' 1, hm' 2]⟩
  have : z ∈ ({u, v, z'} : Finset E) := hu ▸ by simp
  simpa [h₂.symm, h₃.symm] using this

/-- Every triangle over a piece is inside one over its edge. -/
theorem exists_apex_eq {x y u v a : E} (hp : IsPiece T' T x y u v)
    (hf : T'.IsOrderedFace ![x, y, a]) :
    ∃ z, T.IsOrderedFace ![u, v, z] ∧ apex T' x y u v z = a := by
  obtain ⟨g₁, g₂, g₃, hfR⟩ := isOrderedFace_triple.1 hf
  have h3 : ({x, y, a} : Finset E).card = 3 := by simp [Finset.card_insert_of_notMem, g₁, g₂, g₃]
  obtain ⟨t, ⟨ht, hsub⟩, -⟩ := h.existsUnique_triangle hfR h3
  have huv := hp.subset_of_mem ht (hsub (by simp)) (hsub (by simp))
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at huv
  obtain ⟨z, hzu, hzv, rfl⟩ := exists_third (h.card_triangle hfR h3 ht hsub) huv.1 huv.2 hp.ends_ne
  refine ⟨z, isOrderedFace_triple.2 ⟨hp.ends_ne, hzu.symm, hzv.symm, ht⟩, (h.eq_apex hp
    (isOrderedFace_triple.2 ⟨hp.ends_ne, hzu.symm, hzv.symm, ht⟩) hf ?_).symm⟩
  have : a ∈ (({x, y, a} : Finset E) : Set E) := by simp
  simpa using hsub this

/-- **A refinement inherits the orientations of the regions.** -/
theorem exists_isInducedOrientation (ε : T.RegionOrientation) :
    ∃ ε' : T'.RegionOrientation, IsInducedOrientation ε ε' := by
  classical
  have hlist : ∀ v : Fin 3 → E, T'.IsOrderedFace v → ∃ p : Fin 3 → E, T.IsOrderedFace p ∧
      ∀ j, v j ∈ convexHull ℝ (Set.range p) := by
    intro v hv
    have h3 : (Finset.univ.image v).card = 3 := by
      rw [Finset.card_image_of_injective _ hv.1]; simp
    obtain ⟨t, ⟨ht, hsub⟩, -⟩ := h.existsUnique_triangle hv.2 h3
    obtain ⟨p, hp, rfl⟩ := exists_listing (h.card_triangle hv.2 h3 ht hsub)
    exact ⟨p, ⟨hp, ht⟩, fun j => by simpa using hsub (show v j ∈ _ by simp)⟩
  choose! P hP hPm using hlist
  let f : (Fin 3 → E) → ℤ := fun v => ε.toFun (P v) * unitSign (baryDet T (P v) v)
  have key : ∀ p v : Fin 3 → E, T.IsOrderedFace p → T'.IsOrderedFace v →
      (∀ j, v j ∈ convexHull ℝ (Set.range p)) → f v = ε.toFun p * unitSign (baryDet T p v) := by
    intro p v hp hv hvp
    have h3 : (Finset.univ.image v).card = 3 := by
      rw [Finset.card_image_of_injective _ hv.1]; simp
    have hin : ∀ q : Fin 3 → E, T.IsOrderedFace q → (∀ j, v j ∈ convexHull ℝ (Set.range q)) →
        Finset.univ.image q ∈ T.faces ∧ ((Finset.univ.image v : Finset E) : Set E) ⊆
          convexHull ℝ ((Finset.univ.image q : Finset E) : Set E) := fun q hq hq' =>
      ⟨hq.2, by simpa [Set.range_subset_iff] using hq'⟩
    have e := (h.existsUnique_triangle hv.2 h3).unique (hin p hp hvp)
      (hin (P v) (hP v hv) (hPm v hv))
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 3), P v = p ∘ π := by
      have hmem : ∀ i, ∃ j, p j = P v i := fun i => by
        have hm : P v i ∈ Finset.univ.image p := e ▸ by simp
        simpa using hm
      choose j hj using hmem
      have hji : Function.Injective j := fun a b h' => (hP v hv).1 (by rw [← hj a, ← hj b, h'])
      exact ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.1 hji),
        funext fun i => (hj i).symm⟩
    simp only [f]
    rw [hπ, ε.toFun_comp_perm, baryDet_comp_left, unitSign_mul (baryDet_ne hp hv hvp)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]
  refine ⟨{
    toFun := fun v => if T'.IsOrderedFace v then f v else 0
    toFun_eq_zero := fun v hv => if_neg hv
    toFun_eq_one_or := fun v hv => ?_
    toFun_comp_perm := fun v π => ?_
    opposite := fun a b x y hab hns ha hb => ?_ },
    fun p v hp hv hvp => (if_pos hv).trans (key p v hp hv hvp)⟩
  · rw [if_pos hv]
    rcases ε.toFun_eq_one_or _ (hP v hv) with e | e <;>
      rcases unitSign_eq_one_or (baryDet T (P v) v) with e' | e' <;> simp [f, e, e']
  · by_cases hv : T'.IsOrderedFace v
    · have himg : Finset.univ.image (v ∘ π) = Finset.univ.image v := by
        rw [← Finset.image_image, Finset.image_univ_equiv]
      have hv' : T'.IsOrderedFace (v ∘ π) := ⟨hv.1.comp π.injective, himg ▸ hv.2⟩
      rw [if_pos hv, if_pos hv', key _ _ (hP v hv) hv' fun j => hPm v hv _, baryDet_comp_right,
        unitSign_mul (baryDet_ne (hP v hv) hv (hPm v hv))]
      simp only [f]
      ring
    · rw [if_neg hv, if_neg (fun h' => hv ⟨(Function.Injective.of_comp_iff' v π.bijective).1 h'.1,
        by have := h'.2; rwa [← Finset.image_image, Finset.image_univ_equiv] at this⟩), mul_zero]
  · rw [if_pos ha, if_pos hb]
    obtain ⟨hax, hay, hxy, hfa⟩ := isOrderedFace_triple.1 ha
    obtain ⟨hbx, hby, -, hfb⟩ := isOrderedFace_triple.1 hb
    by_cases hsame : ∀ j, ![b, x, y] j ∈ convexHull ℝ (Set.range (P ![a, x, y]))
    · -- one triangle around both: the determinants differ in sign
      rw [key _ _ (hP _ ha) ha (hPm _ ha), key _ _ (hP _ ha) hb hsame]
      have hna := baryDet_ne (hP _ ha) ha (hPm _ ha)
      have hnb := baryDet_ne (hP _ ha) hb hsame
      have hlt : ¬0 < baryDet T (P ![a, x, y]) ![a, x, y] * baryDet T (P ![a, x, y]) ![b, x, y] :=
        fun hgt => hab (h.eq_of_side (hP _ ha) ha hb (hPm _ ha) (hsame 0) hgt)
      rcases mul_neg_iff.1 ((not_lt.1 hlt).lt_of_ne (mul_ne_zero hna hnb)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        <;> simp [unitSign, h1, h2, h1.not_gt, h2.not_gt]
    · -- two triangles: the edge is inside an edge that is not singular
      have he : ({x, y} : Finset E) ∈ T'.faces :=
        T'.down_closed hfa (Finset.subset_insert _ _) (Finset.insert_nonempty _ _)
      obtain ⟨s, hs, hc, hiff⟩ := h.exists_carrier he
      rw [Finset.card_pair hxy] at hc
      have hsub : ∀ {c}, T'.IsOrderedFace ![c, x, y] → s ⊆ Finset.univ.image (P ![c, x, y]) :=
        fun {c} hc' => (hiff _ (hP _ hc').2).1 (by
          have h1 := hPm _ hc' 1
          have h2 := hPm _ hc' 2
          simp only [Finset.coe_insert, Finset.coe_singleton, Finset.coe_image, Finset.coe_univ,
            Set.image_univ, Set.insert_subset_iff, Set.singleton_subset_iff]
          exact ⟨by simpa using h1, by simpa using h2⟩)
      have hs2 : s.card = 2 := by
        by_contra hne
        have hs3 : s.card = 3 := by have := h.card_le s hs; omega
        have eq3 : ∀ {c}, T'.IsOrderedFace ![c, x, y] → Finset.univ.image (P ![c, x, y]) = s :=
          fun {c} hc' => (Finset.eq_of_subset_of_card_le (hsub hc') (by
            rw [Finset.card_image_of_injective _ (hP _ hc').1, hs3]; simp)).symm
        refine hsame fun j => ?_
        have := congrArg (fun t : Finset E => (t : Set E)) ((eq3 hb).trans (eq3 ha).symm)
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this
        exact this ▸ hPm _ hb j
      obtain ⟨u₀, v₀, huv₀, rfl⟩ := Finset.card_eq_two.1 hs2
      have hmem := (hiff _ hs).2 subset_rfl
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff] at hmem
      obtain ⟨u, v, hp⟩ : ∃ u v, IsPiece T' T x y u v := by
        rcases lt_trichotomy (bary T v₀ x) (bary T v₀ y) with hlt | hlt | hlt
        · exact ⟨u₀, v₀, he, hs, hmem.1, hmem.2, hlt⟩
        · exact absurd (eq_of_bary_eq hs huv₀ hmem.1 hmem.2 hlt) hxy
        · exact ⟨v₀, u₀,
            IsPiece.symm ⟨Finset.pair_comm x y ▸ he, hs, hmem.2, hmem.1, hlt⟩⟩
      obtain ⟨za, hta, ea⟩ := h.exists_apex_eq hp (isOrderedFace_rotate.2 ha)
      obtain ⟨zb, htb, eb⟩ := h.exists_apex_eq hp (isOrderedFace_rotate.2 hb)
      have val : ∀ {c z}, T'.IsOrderedFace ![c, x, y] → T.IsOrderedFace ![u, v, z] →
          apex T' x y u v z = c → ∃ m : ℤ, f ![c, x, y] = ε.toFun ![z, u, v] * m ∧
            m = unitSign (bary T u x * bary T v y - bary T v x * bary T u y) := by
        intro c z hc hz ec
        have hm := (h.apex_spec hp hz).2
        rw [ec] at hm
        have hz' : T.IsOrderedFace ![z, u, v] := isOrderedFace_rotate.1 hz
        have hmr : ∀ j, ![c, x, y] j ∈ convexHull ℝ (Set.range ![z, u, v]) := by
          have hr : Set.range ![z, u, v] = Set.range ![u, v, z] := by
            simp only [range_triple]; ext; simp only [mem_insert_iff, mem_singleton_iff]; tauto
          intro j
          rw [hr]
          fin_cases j
          exacts [hm 2, hm 0, hm 1]
        refine ⟨_, ?_, rfl⟩
        rw [key _ _ hz' hc hmr]
        obtain ⟨hzu, hzv, -, -⟩ := isOrderedFace_triple.1 hz'
        have hz0 : ∀ w ∈ convexHull ℝ ({u, v} : Set E), bary T z w = 0 := fun w hw =>
          (bary_spec hp.edge_mem (x := w) (by simpa using hw)).2.1 z (by simp [hzu, hzv])
        have hd : baryDet T ![z, u, v] ![c, x, y] =
            bary T z c * (bary T u x * bary T v y - bary T v x * bary T u y) := by
          simp [baryDet, Matrix.det_fin_three, hz0 x hp.left_mem, hz0 y hp.right_mem]
          ring
        have hne := baryDet_ne hz' hc hmr
        have hpos : 0 < bary T z c := ((bary_spec hz'.2 (x := c) (by simpa using hmr 0)).1 z).lt_of_ne fun e0 =>
          hne (by rw [hd, ← e0, zero_mul])
        rw [hd]
        congr 1
        simp only [unitSign, mul_pos_iff_of_pos_left hpos]
      obtain ⟨m, e₁, hm⟩ := val ha hta ea
      obtain ⟨m', e₂, hm'⟩ := val hb htb eb
      have hop := ε.opposite za zb u v (fun e => hab (by rw [← ea, ← eb, e]))
        (fun hsing => hns (h.isSingularEdge_iff_piece.2 ⟨u, v, hsing, hp⟩))
        (isOrderedFace_rotate.1 hta) (isOrderedFace_rotate.1 htb)
      rw [e₁, e₂, hm, hm', hop, neg_mul]

variable {ι : Type*} {ε : T.RegionOrientation} {ε' : T'.RegionOrientation} {col col' : Finset E → ι}

/-- **The leg at a piece is the leg at its edge.** -/
theorem germLeg_apex (hε : IsInducedOrientation ε ε')
    (hcolour : ∀ r ∈ T'.faces, r.card = 3 → ∀ t ∈ T.faces,
      (r : Set E) ⊆ convexHull ℝ (t : Set E) → col' r = col t)
    {x y u v z : E} (hp : IsPiece T' T x y u v) (ht : T.IsOrderedFace ![u, v, z]) :
    germLeg ε' col' x y (apex T' x y u v z) = germLeg ε col u v z := by
  obtain ⟨hf, hm⟩ := h.apex_spec hp ht
  obtain ⟨g₁, g₂, g₃, hfR⟩ := isOrderedFace_triple.1 hf
  obtain ⟨-, huz, hvz, hfT⟩ := isOrderedFace_triple.1 ht
  have ec : col' {x, y, apex T' x y u v z} = col {u, v, z} :=
    hcolour _ hfR (by simp [Finset.card_insert_of_notMem, g₁, g₂, g₃]) _ hfT (by
      rw [range_triple] at hm
      intro a ha
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl
      exacts [hm 0, hm 1, hm 2])
  have hz0 : ∀ w ∈ convexHull ℝ ({u, v} : Set E), bary T z w = 0 := fun w hw =>
    (bary_spec hp.edge_mem (x := w) (by simpa using hw)).2.1 z (by simp [huz.symm, hvz.symm])
  have hd : baryDet T ![u, v, z] ![x, y, apex T' x y u v z] =
      bary T z (apex T' x y u v z) * (bary T v y - bary T v x) := by
    obtain ⟨-, -, hx, -⟩ := bary_edge hp.edge_mem hp.ends_ne hp.left_mem
    obtain ⟨-, -, hy, -⟩ := bary_edge hp.edge_mem hp.ends_ne hp.right_mem
    simp [baryDet, Matrix.det_fin_three, hz0 x hp.left_mem, hz0 y hp.right_mem]
    rw [show bary T u x = 1 - bary T v x by linarith, show bary T u y = 1 - bary T v y by linarith]
    ring
  have hpos : 0 < baryDet T ![u, v, z] ![x, y, apex T' x y u v z] := by
    rw [hd]
    refine mul_pos (lt_of_le_of_ne ((bary_spec ht.2 (by simpa using hm 2)).1 z) fun e => ?_)
      (sub_pos.2 hp.lt)
    exact baryDet_ne ht hf hm (by rw [hd, ← e, zero_mul])
  simp [germLeg, ec, hε _ _ ht hf hm, unitSign, hpos]

end IsSurfaceRefinement

end Geometry.SimplicialComplex

end
