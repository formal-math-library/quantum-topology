/-
Squares pushed into a submanifold inside the balls.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Discs
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Position
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.CutSphere
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Walls

/-!
# Squares are moved into a thin position inside the balls

Squares in the balls whose rims lie inside a submanifold in thin position are moved, ball by ball
and fixing the spheres, off the walls of its frontier.  Each is connected and then misses the
frontier, so it lies inside with its rim.

## Main results

* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_keepsSet_balls`.
-/

open Set Metric Function Topology BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem.ThinPosition

variable {X : Type*} [TopologicalSpace X] {P C₀ : Set X} {m : ℕ} {D : DiscSystem P m}

/-- Squares with two-sided collars in the balls, with rims inside the submanifold, are moved into
it by an isotopy fixed on the spheres and outside the balls. -/
theorem exists_keepsSet_balls (T₀ : D.ThinPosition C₀) (hX : IsPared P) (hm : 0 < m) {n : ℕ}
    (f : Fin n → C(I × I, X))
    (hdis : Pairwise fun k l => Disjoint (range (f k)) (range (f l)))
    (hfP : ∀ k p, f k p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hside : ∀ k p, (∃ i b z, f k p = D.side i b z) ∨ f k p ∈ parabolic P → p.1 = 0 ∨ p.1 = 1)
    (hcol : ∀ k, ∃ c : closedBall (0 : ℂ) 1 × ℝ → X, IsEmbedding c ∧ range c ⊆ D.cut ∧
      IsOpen (Subtype.val ⁻¹' range c : Set D.cut) ∧ (range fun z => c (z, 0)) = range (f k))
    (hrim : ∀ k p, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 → f k p ∈ interior C₀) :
    ∃ h, KeepsSet P h ∧ (∀ y, y ∉ D.cut ∨ y ∈ D.cutSphere → h 1 y = y) ∧
      ∀ k, h 1 '' range (f k) ⊆ interior C₀ := by
  classical
  have := hX.t2Space
  have := hX.compactSpace
  have := hX.connectedSpace
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1
    (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hfcut : ∀ k p, f k p ∈ D.cut := fun k p => by
    obtain ⟨c, -, hc, -, hmid⟩ := hcol k
    obtain ⟨z, hz⟩ := hmid.symm.subset (mem_range_self p)
    exact hz ▸ hc (mem_range_self (z, 0))
  have hfB : ∀ k p, range (f k) ⊆ connectedComponentIn D.cut (f k p) := fun k p =>
    (isPreconnected_range (f k).continuous).subset_connectedComponentIn (mem_range_self p)
      (range_subset_iff.2 (hfcut k))
  -- a point of a square on the sphere is on its rim, inside
  have hsphere : ∀ k p, f k p ∈ D.cutSphere → f k p ∈ interior C₀ := fun k p hp => hrim k p <| by
    rcases hp with hp | hp
    · obtain ⟨i, b, z, hz⟩ := mem_iUnion₂.1 hp
      exact (hside k p (Or.inl ⟨i, b, z, hz.symm⟩)).imp_right Or.inl
    · by_cases hP : f k p ∈ P
      · exact Or.inr (Or.inr ((hfP k p).1 hP))
      · exact (hside k p (Or.inr (subset_closure ⟨hp, hP⟩))).imp_right Or.inl
  have hcorner : ∀ k, f k (0, 0) ∈ interior C₀ ∩ D.cutSphere := fun k =>
    ⟨hrim k _ (Or.inl rfl), Or.inr (hX.subset_boundary ((hfP k _).2 (Or.inl rfl)))⟩
  have hwallfr : ∀ l, range (T₀.walls.wall l) ⊆ frontier C₀ ∩ D.cut := fun l y hy =>
    let h := T₀.walls.iUnion_wall.subset (mem_iUnion.2 ⟨l, hy⟩)
    ⟨h.1.resolve_right (notMem_empty y), h.2⟩
  -- the balls one after another
  obtain ⟨h, hh, hh0, hfix, -, hin⟩ : ∃ h : I → X ≃ₜ X,
      Continuous (fun p : I × X => h p.1 p.2) ∧ h 0 = Homeomorph.refl X ∧
      (∀ t y, y ∉ D.cut ∨ y ∈ D.cutSphere → h t y = y) ∧
      (∀ t y, connectedComponentIn D.cut y ∉ (D.finite_balls hX.isManifold hm).toFinset →
        h t y = y) ∧
      ∀ k, connectedComponentIn D.cut (f k (0, 0)) ∈ (D.finite_balls hX.isManifold hm).toFinset →
        h 1 '' range (f k) ⊆ interior C₀ := by
    induction (D.finite_balls hX.isManifold hm).toFinset using Finset.induction with
    | empty =>
      exact ⟨fun _ => Homeomorph.refl X, continuous_snd, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun k hk => absurd hk (Finset.notMem_empty _)⟩
    | insert B s hBs ih =>
      obtain ⟨h, hh, hh0, hfix, hrest, hin⟩ := ih
      -- an empty or irrelevant set needs no motion
      by_cases hB : ∃ x ∈ D.cut, connectedComponentIn D.cut x = B
      swap
      · refine ⟨h, hh, hh0, hfix, fun t y hy =>
            hrest t y fun h' => hy (Finset.mem_insert_of_mem h'),
          fun k hk => hin k ((Finset.mem_insert.1 hk).resolve_left fun e =>
            hB ⟨_, hfcut k _, e⟩)⟩
      obtain ⟨x, hx, rfl⟩ := hB
      set B := connectedComponentIn D.cut x with hBdef
      have hball := D.isBallPair_cutSphere hX.isManifold hx
      have hfr : ∀ y ∈ B, y ∈ frontier B → y ∈ D.cutSphere := fun y hy hyfr =>
        by_contra fun hs =>
          hyfr.2 (mem_interior_component hX.isManifold hy fun h' => hs (Or.inl h'))
      have inB : ∀ {S : Set X}, IsPreconnected S → S ⊆ D.cut → ∀ y ∈ S, y ∈ B → S ⊆ B :=
        fun hS hsub y hy hyB => by
          rw [hBdef, connectedComponentIn_eq hyB]
          exact hS.subset_connectedComponentIn hy hsub
      let ι := {k // f k (0, 0) ∈ B}
      let κ := {l // T₀.walls.wall l (0, 0) ∈ B}
      choose c hc hccut hcopen hcmid using fun k : ι => hcol k.1
      choose e he hecut heopen hemid using fun l : κ => T₀.walls.collar l.1
      have cB : ∀ {g : C(I × I, X)} {d : closedBall (0 : ℂ) 1 × ℝ → X}, IsEmbedding d →
          range d ⊆ D.cut → (range fun z => d (z, 0)) = range g → g (0, 0) ∈ B →
          IsOpen (Subtype.val ⁻¹' range d : Set D.cut) →
          IsEmbedding d ∧ range d ⊆ B ∧ IsOpen (Subtype.val ⁻¹' range d : Set B) := by
        intro g d hd hdcut hmid hg hopen
        obtain ⟨z, hz⟩ := hmid.symm.subset (mem_range_self ((0 : I), (0 : I)))
        exact ⟨hd, inB (isPreconnected_range hd.continuous) hdcut _ ⟨(z, 0), hz⟩ hg,
          hopen.preimage (continuous_inclusion (connectedComponentIn_subset _ _))⟩
      have hcB := fun k : ι => cB (hc k) (hccut k) (hcmid k) k.2 (hcopen k)
      have heB := fun l : κ => cB (he l) (hecut l) (hemid l) l.2 (heopen l)
      obtain ⟨g, hg, hg0, hgfix, hgdis⟩ := exists_isotopy_avoiding hball hfr c e hcB heB
        (fun k k' hkk => show Disjoint (range fun z => c k (z, 0)) (range fun z => c k' (z, 0)) by
          rw [hcmid, hcmid]; exact hdis fun h' => hkk (Subtype.ext h'))
        (fun l l' hll => show Disjoint (range fun z => e l (z, 0)) (range fun z => e l' (z, 0)) by
          rw [hemid, hemid]; exact T₀.walls.disjoint_wall fun h' => hll (Subtype.ext h'))
        (fun k l z z' hz _ heq => by
          obtain ⟨p, hp⟩ := (hcmid k).subset ⟨z, rfl⟩
          have hT : c k (z, 0) ∈ D.cutSphere := by
            refine (mem_sphere_iff_of_isOpenEmbedding hball
              (c := fun p => ⟨c k p, (hcB k).2.1 ⟨p, rfl⟩⟩) ⟨(hc k).codRestrict B _, ?_⟩
              (z, 0)).2 hz
            convert (hcB k).2.2 using 1
            ext ⟨v, hv⟩
            simp
          replace hp : f k.1 p = c k (z, 0) := hp
          have hi := hsphere k.1 p (hp ▸ hT)
          rw [hp, heq] at hi
          exact (hwallfr l.1 ((hemid l).subset ⟨z', rfl⟩)).1.2 hi)
      refine ⟨fun t => (h t).trans (g t), hg.comp (continuous_fst.prodMk hh), ?_, fun t y hy => ?_,
        fun t y hy => ?_, fun k hk => ?_⟩
      · show (h 0).trans (g 0) = _
        rw [hh0, hg0]
        rfl
      · show g t (h t y) = y
        rw [hfix t y hy]
        exact hgfix t y fun hyB =>
          hy.resolve_left (not_not.2 (connectedComponentIn_subset _ _ hyB))
      · show g t (h t y) = y
        rw [hrest t y fun h' => hy (Finset.mem_insert_of_mem h')]
        exact hgfix t y fun hyB => absurd (Finset.mem_insert.2
          (Or.inl (connectedComponentIn_eq hyB).symm)) hy
      · show (g 1 ∘ h 1) '' range (f k) ⊆ _
        rw [image_comp]
        by_cases hks : connectedComponentIn D.cut (f k (0, 0)) ∈ s
        · -- a square already inside stays
          have hne : connectedComponentIn D.cut (f k (0, 0)) ≠ B := fun e => hBs (e ▸ hks)
          have hcut : h 1 '' range (f k) ⊆ D.cut := by
            rintro _ ⟨y, ⟨p, rfl⟩, rfl⟩
            by_contra hy
            rw [(h 1).injective (hfix 1 _ (Or.inl hy))] at hy
            exact hy (hfcut k p)
          have hsub : h 1 '' range (f k) ⊆ connectedComponentIn D.cut (f k (0, 0)) :=
            ((isPreconnected_range (f k).continuous).image _ (h 1).continuous.continuousOn
              ).subset_connectedComponentIn
              ⟨_, mem_range_self _, hfix 1 _ (Or.inr (hcorner k).2)⟩ hcut
          rintro _ ⟨y, hy, rfl⟩
          rw [hgfix 1 y fun hyB => absurd ((connectedComponentIn_eq (hsub hy)).trans
            (connectedComponentIn_eq hyB).symm) hne]
          exact hin k hks hy
        · have hkB : connectedComponentIn D.cut (f k (0, 0)) = B :=
            (Finset.mem_insert.1 hk).resolve_right hks
          have hkmem : f k (0, 0) ∈ B := hkB ▸ mem_connectedComponentIn (hfcut k _)
          have hid : h 1 '' range (f k) = range (f k) := by
            refine (image_congr fun y hy => hrest 1 y ?_).trans (image_id _)
            rwa [← connectedComponentIn_eq (hfB k (0, 0) hy)]
          rw [hid]
          have hgB : g 1 '' range (f k) ⊆ B := by
            rintro _ ⟨y, hy, rfl⟩
            by_contra hgy
            rw [(g 1).injective (hgfix 1 _ fun h' => absurd h' hgy)] at hgy
            exact hgy (hkB.subset (hfB k (0, 0) hy))
          -- missing the frontier and starting inside
          have hoff : ∀ y ∈ g 1 '' range (f k), y ∉ frontier C₀ := fun y hy hyfr => by
            obtain ⟨l, hl⟩ := mem_iUnion.1 (T₀.walls.iUnion_wall.symm.subset
              ⟨Or.inl hyfr, connectedComponentIn_subset _ _ (hgB hy)⟩)
            have hlB : T₀.walls.wall l (0, 0) ∈ B := inB (isPreconnected_range
              (T₀.walls.wall l).continuous) (fun v hv => (hwallfr l hv).2) y hl (hgB hy)
              (mem_range_self _)
            have hd := hgdis ⟨k, hkmem⟩ ⟨l, hlB⟩
            rw [hcmid, hemid] at hd
            exact disjoint_left.1 hd hy hl
          have hC := T₀.isNormal.isFibred.1
          refine ((isPreconnected_range (f k).continuous).image _
            (g 1).continuous.continuousOn).subset_left_of_subset_union isOpen_interior
            hC.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
            (fun y hy => (em (y ∈ C₀)).imp
              (fun h' => by_contra fun hn => hoff y hy ⟨subset_closure h', hn⟩) id)
            ⟨f k (0, 0), ⟨_, mem_range_self _, hgfix 1 _ fun _ => (hcorner k).2⟩, (hcorner k).1⟩
  refine ⟨h, ⟨hh, hh0, fun t => ?_⟩, hfix 1, fun k => hin k ?_⟩
  · exact (image_congr fun y hy => hfix t y (Or.inr (Or.inr (hX.subset_boundary hy)))).trans
      (image_id P)
  · exact (D.finite_balls hX.isManifold hm).mem_toFinset.2 (mem_image_of_mem _ (hfcut k _))

end SkeinStructure.Guts.DiscSystem.ThinPosition

end
