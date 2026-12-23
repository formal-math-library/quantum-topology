/-
The boundary fields of cylinders.
-/
import Canon.BlobComplex.CylinderBoundary

/-!
# Boundary fields of cylinders

The boundary of a product field on a closed manifold is the field on each end.  Fields `a`, `b`
on `Y` with boundary value `d`, together with `d × [s, t]` on the side, assemble to a field on
the boundary of `Y × [s, t]`.
-/

open Set Topology

noncomputable section

namespace BlobComplex

variable {k : ℕ} {s t : ℝ}

namespace Manifold

/-- The boundary of a manifold has no boundary. -/
theorem rim_boundary : ∀ {k : ℕ} (Y : Manifold (k + 1)), Y.boundary.rim = ∅
  | 0, _ => rfl
  | _ + 1, _ => TopManifold.boundary_eq_empty_of_forall_exists_chart
      TopManifold.exists_chart_boundary

theorem continuous_cylinderParts (Y : Manifold k) (h : s < t) :
    Continuous (Y.cylinderParts h) :=
  continuous_sumElim.2
    ⟨continuous_sumElim.2 ⟨ContinuousMap.continuous _, ContinuousMap.continuous _⟩,
      ContinuousMap.continuous _⟩

theorem cylinderParts_surjective (Y : Manifold k) (h : s < t) :
    Function.Surjective (Y.cylinderParts h) := by
  rintro ⟨⟨y, x⟩, hx⟩
  rcases (Y.mem_boundarySet_cylinder h _).1 hx with hy | hx | hx
  · exact ⟨Sum.inr (⟨y, hy⟩, x), rfl⟩
  · exact ⟨Sum.inl (Sum.inl y), Subtype.ext (Prod.ext rfl (Subtype.ext hx.symm))⟩
  · exact ⟨Sum.inl (Sum.inr y), Subtype.ext (Prod.ext rfl (Subtype.ext hx.symm))⟩

/-- The two ends of a cylinder on a manifold without boundary are its whole boundary. -/
theorem cylinderEnds_bijective (Y : Manifold k) (h : s < t) (hY : Y.rim = ∅) :
    Function.Bijective (fun p : Y.sum Y => Y.cylinderParts h (Sum.inl p)) := by
  constructor
  · rintro (y | y) (z | z) he <;> have he := congrArg Subtype.val he
    · exact congrArg Sum.inl (congrArg Prod.fst he)
    · exact (h.ne (congrArg (fun p : Y × Icc s t => (p.2 : ℝ)) he)).elim
    · exact (h.ne' (congrArg (fun p : Y × Icc s t => (p.2 : ℝ)) he)).elim
    · exact congrArg Sum.inr (congrArg Prod.fst he)
  · intro w
    obtain ⟨p | ⟨⟨y, hy⟩, x⟩, rfl⟩ := Y.cylinderParts_surjective h w
    · exact ⟨p, rfl⟩
    · exact (hY.subset hy).elim

/-- The ends of a cylinder on a manifold without boundary. -/
def endsHomeo (Y : Manifold k) (h : s < t) (hY : Y.rim = ∅) :
    Y.sum Y ≃ₜ (Y.cylinder h).boundary :=
  homeoOfBijective (fun p : Y.sum Y => Y.cylinderParts h (Sum.inl p))
    ((Y.continuous_cylinderParts h).comp continuous_inl) (Y.cylinderEnds_bijective h hY)

/-- In dimension `0` the parts of the boundary of a cylinder are disjoint. -/
theorem cylinderParts_bijective_zero (Y : Manifold 0) (h : s < t) :
    Function.Bijective (Y.cylinderParts h) := by
  refine ⟨?_, Y.cylinderParts_surjective h⟩
  rintro (p | q) (p' | q') he
  · exact congrArg Sum.inl ((Y.cylinderEnds_bijective h Y.rim_eq_empty_of_zero).1 he)
  · exact (Y.rim_eq_empty_of_zero.subset q'.1.2).elim
  · exact (Y.rim_eq_empty_of_zero.subset q.1.2).elim
  · exact (Y.rim_eq_empty_of_zero.subset q.1.2).elim

/-- The gluing of the ends and the side of a cylinder along the corners. -/
def cylinderCorners (Y : Manifold (k + 1)) (h : s < t) :
    Gluing ((Y.sum Y).sum (Y.side h)) (Y.cylinder h).boundary where
  seam := Y.boundary.sum Y.boundary
  fst := ⟨fun p => ⟨Sum.inl (boundarySum Y Y p).1,
      (inl_mem_boundarySet _).2 (boundarySum Y Y p).2⟩,
    Continuous.subtype_mk (continuous_inl.comp
      (continuous_subtype_val.comp (boundarySum Y Y).continuous)) _⟩
  snd := ⟨fun p => ⟨Sum.inr (Y.boundary.endsHomeo h (rim_boundary Y) p).1,
      (inr_mem_boundarySet (X := Y.sum Y) (Y := Y.side h) _).2
        (Y.boundary.endsHomeo h (rim_boundary Y) p).2⟩,
    Continuous.subtype_mk (continuous_inr.comp
      (continuous_subtype_val.comp (Y.boundary.endsHomeo h (rim_boundary Y)).continuous)) _⟩
  fst_injective _ _ he :=
    (boundarySum Y Y).injective (Subtype.ext (Sum.inl.inj (congrArg Subtype.val he)))
  snd_injective _ _ he := (Y.boundary.endsHomeo h (rim_boundary Y)).injective
    (Subtype.ext (Sum.inr.inj (congrArg Subtype.val he)))
  disjoint_range := disjoint_left.2 fun _ hx hy => by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, hq⟩ := hy
    exact Sum.inr_ne_inl (congrArg Subtype.val hq)
  proj := ⟨Y.cylinderParts h, Y.continuous_cylinderParts h⟩
  proj_surjective := Y.cylinderParts_surjective h
  proj_eq_iff x y := by
    constructor
    · intro he
      have he := congrArg Subtype.val he
      rcases x with x | ⟨⟨x, hx⟩, u⟩ <;> rcases y with y | ⟨⟨y, hy⟩, v⟩
      · refine Or.inl (congrArg Sum.inl ?_)
        rcases x with x | x <;> rcases y with y | y
        · exact congrArg Sum.inl (congrArg Prod.fst he)
        · exact (h.ne (congrArg (fun p : Y × Icc s t => (p.2 : ℝ)) he)).elim
        · exact (h.ne' (congrArg (fun p : Y × Icc s t => (p.2 : ℝ)) he)).elim
        · exact congrArg Sum.inr (congrArg Prod.fst he)
      · rcases x with x | x <;> obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
        · exact Or.inr ⟨Sum.inl ⟨y, hy⟩, Or.inl ⟨congrArg (fun z => Sum.inl (Sum.inl z)) h1,
            congrArg Sum.inr (Prod.ext rfl h2.symm)⟩⟩
        · exact Or.inr ⟨Sum.inr ⟨y, hy⟩, Or.inl ⟨congrArg (fun z => Sum.inl (Sum.inr z)) h1,
            congrArg Sum.inr (Prod.ext rfl h2.symm)⟩⟩
      · rcases y with y | y <;> obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
        · exact Or.inr ⟨Sum.inl ⟨x, hx⟩, Or.inr ⟨congrArg Sum.inr (Prod.ext rfl h2),
            congrArg (fun z => Sum.inl (Sum.inl z)) h1.symm⟩⟩
        · exact Or.inr ⟨Sum.inr ⟨x, hx⟩, Or.inr ⟨congrArg Sum.inr (Prod.ext rfl h2),
            congrArg (fun z => Sum.inl (Sum.inr z)) h1.symm⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        exact Or.inl rfl
    · rintro (rfl | ⟨p | p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> rfl

end Manifold

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields n)

/-- The restriction of a product field on a closed manifold to each of the two ends. -/
theorem bd_map_prod (B : Manifold k) (hk : k < n) (hB : B.rim = ∅) (c : S.Field B) (h : s < t) :
    S.bd (S.map (B.cylinderHomeo h) (S.prod B hk c)) =
      S.map (B.endsHomeo h hB) (S.sumEquiv B B (c, c)) := by
  let j : B.sum B ≃ₜ B.prodInterval.boundary :=
    (B.endsHomeo h hB).trans (Manifold.boundaryMap (B.cylinderHomeo h)).symm
  have hj0 : ∀ b, (j (Sum.inl b)).1 = (b, (0 : unitInterval)) := fun b =>
    Prod.ext rfl (Subtype.ext (by
      show ((iccHomeoI s t h) _ : ℝ) = 0
      rw [iccHomeoI_apply_coe]
      simp))
  have hj1 : ∀ b, (j (Sum.inr b)).1 = (b, (1 : unitInterval)) := fun b =>
    Prod.ext rfl (Subtype.ext (by
      show ((iccHomeoI s t h) _ : ℝ) = 1
      rw [iccHomeoI_apply_coe]
      simp [(sub_pos.2 h).ne']))
  obtain ⟨r, hr⟩ := S.bd_prod_end B hk c
      ⟨fun b => j (Sum.inl b), j.continuous.comp continuous_inl⟩ 0 (Or.inl rfl) hj0
    B (.homeo j) (fun _ => rfl) (j.injective.comp Sum.inr_injective)
  obtain ⟨r', hr'⟩ := S.bd_prod_end B hk c
      ⟨fun b => j (Sum.inr b), j.continuous.comp continuous_inr⟩ 1 (Or.inr rfl)
    hj1 B (.homeo ((Homeomorph.sumComm B B : B.sum B ≃ₜ B.sum B).trans j)) (fun _ => rfl)
    (((Homeomorph.sumComm B B : B.sum B ≃ₜ B.sum B).trans j).injective.comp Sum.inr_injective)
  have hr : S.map j (S.sumEquiv B B (c, r)) = S.bd (S.prod B hk c) := Option.some.inj hr
  have hr' : S.map ((Homeomorph.sumComm B B : B.sum B ≃ₜ B.sum B).trans j)
      (S.sumEquiv B B (c, r')) = S.bd (S.prod B hk c) := Option.some.inj hr'
  replace hr' := ((congrArg (S.map j) (S.map_sumComm B B c r').symm).trans
    (S.map_trans _ j _).symm).trans hr'
  have hcr := Prod.ext_iff.1 ((S.sumEquiv B B).injective ((S.map j).injective (hr.trans hr'.symm)))
  obtain rfl : r = c := hcr.2
  rw [S.bd_map, ← hr, S.map_trans, S.map_symm]

/-- A field glues along a gluing whose two copies of the seam are the whole boundary, if it
restricts to the same field on both. -/
theorem exists_glue_of_seams {X W : Manifold (k + 1)} (g : Gluing X W) (hk : k ≤ n)
    (j : g.seam.sum g.seam ≃ₜ X.boundary) (hj : ∀ p, j p = g.seams p) {x : S.Field X}
    (δ : S.Field g.seam) (hbd : S.bd x = S.map j (S.sumEquiv _ _ (δ, δ))) :
    ∃ w, S.glue g x = some w ∧ S.Assembles g.proj x w := by
  obtain ⟨r⟩ := S.nonempty_unique_field (Manifold.none k) hk inferInstance
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (S.isSome_glue g (Manifold.none k)
    (.homeo ((Manifold.sumNone _).trans j)) hj x δ r.default (congrArg some
      ((S.map_trans _ _ _).trans
        (by rw [S.map_sumNone _ _ _ r.uniq, hbd]))))
  exact ⟨w, hw, .glue g (.homeo (Homeomorph.refl _)), fun _ => rfl,
    (congrArg (fun o => Option.bind o _) hw).trans (congrArg some (S.map_refl _ w))⟩

/-- Two fields on `Y` with boundary value `d` and the product field on the side assemble to a
field on the boundary of the cylinder. -/
theorem exists_cylinderBoundary : ∀ {k : ℕ} (Y : Manifold k) (hk : k ≤ n)
    (d : S.BoundaryValue Y) (a b : S.Field Y), S.HasBoundary a d → S.HasBoundary b d →
      ∀ {s t : ℝ} (h : s < t), ∃ e, S.Assembles (Y.cylinderParts h)
        (S.sumEquiv _ _ (S.sumEquiv Y Y (a, b), S.sideField Y hk d h)) e
  | 0, Y, _, _, _, _, _, _, _, _, h =>
    ⟨_, Assembles.homeo (Manifold.homeoOfBijective _ (Y.continuous_cylinderParts h)
      (Y.cylinderParts_bijective_zero h)) _⟩
  | m + 1, Y, hk, d, a, b, ha, hb, s, t, h => by
    let B := Y.boundary
    let g := Y.cylinderCorners h
    let j : (B.sum B).sum (B.sum B) ≃ₜ ((Y.sum Y).sum (Y.side h)).boundary :=
      ((Manifold.boundarySum Y Y).sumCongr (B.endsHomeo h (Manifold.rim_boundary Y)) :
        (B.sum B).sum (B.sum B) ≃ₜ (Y.sum Y).boundary.sum (Y.side h).boundary).trans
          (Manifold.boundarySum (Y.sum Y) (Y.side h))
    have hside : S.bd (S.sideField Y hk d h) =
        S.map (B.endsHomeo h (Manifold.rim_boundary Y)) (S.sumEquiv B B (d, d)) :=
      S.bd_map_prod B hk (Manifold.rim_boundary Y) d h
    have hval : S.map j (S.sumEquiv _ _ (S.sumEquiv B B (d, d), S.sumEquiv B B (d, d))) =
        S.bd (S.sumEquiv _ _ (S.sumEquiv Y Y (a, b), S.sideField Y hk d h)) := by
      rw [S.bd_sumEquiv, S.bd_sumEquiv, hside, show S.bd a = d from ha, show S.bd b = d from hb]
      refine (S.map_trans _ _ _).trans (congrArg _ ?_)
      exact S.map_sumEquiv (Manifold.boundarySum Y Y) (B.endsHomeo h (Manifold.rim_boundary Y)) _ _
    obtain ⟨w, -, hw⟩ := S.exists_glue_of_seams g (Nat.le_of_succ_le hk) j
      (fun p => Subtype.ext (by rcases p with (p | p) | (p | p) <;> rfl)) _ hval.symm
    exact ⟨w, hw⟩

end SystemOfFields

end BlobComplex

end
