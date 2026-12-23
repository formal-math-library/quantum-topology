/-
The little disks operad of a `G`-universe.
-/
import Canon.AlgebraicTopology.Operad.Basic
import Canon.Topology.SequentialColimit
import Canon.Topology.SequentialColimit.Lemmas
import Canon.AlgebraicTopology.Spectrum.LMS.Universe

import Canon.AlgebraicTopology.Operad.LittleDisks.Composition

/-!
# The little disks operad of a universe

Let `U` be a `G`-universe.  For a finite-dimensional subrepresentation `V` of `U` the spaces
`D_V(U)_j` of `j`-tuples of nonoverlapping little disks in the unit disk of `V` form a
`G`-operad: `G` conjugates each disk, the symmetric group permutes the entries, the unit is the
identity disk and the structure maps compose the disks.  For `V ⊆ W` the disk `v ↦ a v + b` is
taken to the disk `w ↦ a w + b`, and the little disks operad of `U` is the colimit
`D(U) = colim_V D_V(U)`.

The colimit is carried by the configurations of little disks in `U` itself, every configuration
lying in some `V`, with the colimit topology of the stages `D_V(U)_j`.

## Main definitions

* `GOperad.littleDisksOfUniverse 𝒰`: the little disks operad `D(U)`.
-/

noncomputable section

namespace GOperad

universe u v

open Function Topology Operad CoordinateFree

variable {G : Type v} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

/-- The underlying set of `D(U)_j = colim_V D_V(U)_j`: the configurations of `j` little disks in
`U`; each has its centres in a finite-dimensional subrepresentation `V`. -/
def LittleDisksOfUniverseOps (_𝒰 : GUniverse G U) (j : ℕ) : Type u := LittleDiskConfig U j

/-- The colimit topology of the stages `D_V(U)_j`, over the finite-dimensional subrepresentations
`V` of the universe. -/
instance (𝒰 : GUniverse G U) (j : ℕ) : TopologicalSpace (LittleDisksOfUniverseOps 𝒰 j) :=
  ⨆ V : 𝒰.indexingSet.carrier, .coinduced (LittleDiskConfig.map V.1.subtypeₗᵢ (j := j))
    inferInstance

/-- The little disks operad `D(U) = colim_V D_V(U)` of a `G`-universe `U`, a `G`-operad: the
`j`-th space is the colimit of the spaces `D_V(U)_j` of `j`-tuples of nonoverlapping little disks
in the unit disks of the finite-dimensional subrepresentations `V`; `g ∈ G` conjugates each disk,
`v ↦ a v + b` going to `v ↦ a v + g b`, the symmetric group permutes the entries, the unit is the
identity disk, and the composition has the entries `f_i ∘ g_{i,l}` in lexicographic order.

Convention: `U` is the union of its finite-dimensional subrepresentations `V`. This loses nothing: `colim_V D_V(U)` reads only that union, itself a universe with the same `V`, so any other universe is replaced by it. So the colimit is carried by the tuples of little disks of `U`. `G` is discrete.

See more: blumberg-hill-operadic-norms p.8
See more: blumberg-hill-operadic-norms p.9; blumberg-hill-operadic-norms p.8 -/
def littleDisksOfUniverse [DiscreteTopology G] (𝒰 : GUniverse G U) : GOperad.{u, v} G :=
  have hincl : ∀ (V : 𝒰.indexingSet.carrier) j, Continuous (X := LittleDiskConfig V.1 j)
      (Y := LittleDisksOfUniverseOps 𝒰 j) (LittleDiskConfig.map V.1.subtypeₗᵢ) :=
    fun V _ ↦ continuous_iSup_rng (i := V) continuous_coinduced_rng
  have hrc : ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      Continuous fun d : LittleDisk E ↦ (d.radius, d.centre) := by
    intros; exact continuous_induced_dom
  have hmap : ∀ {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] (f : E →ₗᵢ[ℝ] F) j, Continuous (LittleDiskConfig.map f (j := j)) := by
    intro E F _ _ _ _ f j
    refine (continuous_pi fun r ↦ continuous_induced_rng.2 ?_).subtype_mk _
    have h := hrc.comp ((continuous_apply r).comp (continuous_subtype_val (p := fun c :
      Fin j → LittleDisk E ↦ Pairwise fun r s ↦ (c r).Apart (c s))))
    exact (continuous_fst.comp h).prodMk (f.continuous.comp (continuous_snd.comp h))
  have hcomp : ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k} (js : Fin k → ℕ),
      Continuous fun p : LittleDiskConfig E k × (∀ i, LittleDiskConfig E (js i)) ↦
        LittleDiskConfig.comp js p.1 p.2 := by
    intro E _ _ k js
    have hd : Continuous fun p : LittleDisk E × LittleDisk E ↦ p.1.comp p.2 := by
      have h1 := hrc.comp (continuous_fst (X := LittleDisk E) (Y := LittleDisk E))
      have h2 := hrc.comp (continuous_snd (X := LittleDisk E) (Y := LittleDisk E))
      exact continuous_induced_rng.2 (((continuous_fst.comp h1).mul (continuous_fst.comp h2)).prodMk
        (((continuous_fst.comp h1).smul (continuous_snd.comp h2)).add (continuous_snd.comp h1)))
    refine (continuous_pi fun m ↦ hd.comp (.prodMk ?_ ?_)).subtype_mk _
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_apply _).comp (continuous_subtype_val.comp
        ((continuous_apply _).comp continuous_snd))
  have hmc : ∀ {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] (f : E →ₗᵢ[ℝ] F) {k} (js : Fin k → ℕ) c d,
      LittleDiskConfig.map f (LittleDiskConfig.comp js c d) =
        LittleDiskConfig.comp js (LittleDiskConfig.map f c) fun i ↦
          LittleDiskConfig.map f (d i) := by
    intro E F _ _ _ _ f k js c d
    refine Subtype.ext (funext fun m ↦ ?_)
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
    simp only [LittleDiskConfig.map, LittleDiskConfig.comp, Equiv.symm_apply_apply]
    exact LittleDisk.ext rfl (by simp only [LittleDisk.comp, map_add, map_smul])
  { ops := LittleDisksOfUniverseOps 𝒰
    uniqueZero := { default := ⟨Fin.elim0, fun r ↦ r.elim0⟩,
                    uniq := fun _ ↦ Subtype.ext (funext fun r ↦ r.elim0) }
    one := ⟨fun _ ↦ ⟨1, 0, one_pos, by simp, fun _ ↦ rfl⟩, fun r s h ↦ (h (Subsingleton.elim r s)).elim⟩
    relabel e c := ⟨c.1 ∘ e.symm, c.2.comp_of_injective e.symm.injective⟩
    comp js c d := LittleDiskConfig.comp js c d
    continuous_relabel {m n} e := continuous_iSup_dom.2 fun V ↦ continuous_coinduced_dom.2 <|
      (hincl V n).comp (((continuous_pi fun r ↦ continuous_apply (e.symm r)).comp
        continuous_subtype_val).subtype_mk fun c : LittleDiskConfig V.1 m ↦
          c.2.comp_of_injective e.symm.injective)
    continuous_comp {k} js := by
      obtain ⟨A, -⟩ := 𝒰.standardIndexingSet.exists_indexingSequence
      choose N hN using A.exists_mem
      let ι : ∀ {V W : Submodule ℝ U}, V ≤ W → (V →ₗᵢ[ℝ] W) := fun h ↦
        { toLinearMap := Submodule.inclusion h, norm_map' := fun _ ↦ rfl }
      have hlc : ∀ n j, LocallyCompactSpace (LittleDiskConfig (A.space n) j) := fun n j ↦ by
        have := (A.space_mem n).1
        have : LocallyCompactSpace (LittleDisk (A.space n)) :=
          (IsInducing.induced fun d : LittleDisk (A.space n) ↦
            (d.radius, d.centre)).locallyCompactSpace
            ⟨{p | 0 < p.1}, {p | p.1 + ‖p.2‖ ≤ 1} ∩ {p | Subsingleton (A.space n) → p.1 = 1},
              isOpen_lt continuous_const continuous_fst,
              (isClosed_le (by fun_prop) continuous_const).inter (isClosed_imp isOpen_const
                (isClosed_eq continuous_fst continuous_const)), Set.ext fun p ↦
                ⟨by rintro ⟨d, rfl⟩; exact ⟨d.radius_pos, d.radius_add_norm_le, d.radius_eq_one⟩,
                  fun h ↦ ⟨⟨p.1, p.2, h.1, h.2.1, h.2.2⟩, rfl⟩⟩⟩
        have hr := fun r ↦
          hrc.comp (continuous_apply (A := fun _ : Fin j ↦ LittleDisk (A.space n)) r)
        have hC : IsClosed {c : Fin j → LittleDisk (A.space n) | Pairwise fun r s ↦
            (c r).Apart (c s)} := by
          simp only [Pairwise, LittleDisk.apart_iff, Set.ofPred_forall]
          exact isClosed_iInter fun r ↦ isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
            isClosed_le ((continuous_fst.comp (hr r)).add (continuous_fst.comp (hr s)))
              ((continuous_snd.comp (hr r)).sub (continuous_snd.comp (hr s))).norm
        exact hC.locallyCompactSpace
      have hseq : ∀ j, IsSeqUnion (X := LittleDisksOfUniverseOps 𝒰 j)
          (fun n ↦ LittleDiskConfig (A.space n) j)
          fun n ↦ LittleDiskConfig.map (A.space n).subtypeₗᵢ :=
        fun j ↦ by
        refine ⟨fun n c c' h ↦ Subtype.ext (funext fun r ↦ ?_), fun n ↦
          ⟨LittleDiskConfig.map (ι (A.monotone_space n.le_succ)), hmap _ j, rfl⟩, fun c ↦ ?_,
          fun W ↦ ?_⟩
        · have h' := congrFun (congrArg Subtype.val h) r
          have h1 := congrArg LittleDisk.radius h'
          have h2 := congrArg LittleDisk.centre h'
          exact LittleDisk.ext h1 (Subtype.ext h2)
        · obtain ⟨x₀, hx₀⟩ : ∃ x : U, x = 0 → Subsingleton U := by
            rcases subsingleton_or_nontrivial U with hU | hU
            · exact ⟨0, fun _ ↦ hU⟩
            · obtain ⟨x, hx⟩ := exists_ne (0 : U)
              exact ⟨x, fun h ↦ absurd h hx⟩
          exact ⟨max (N x₀) (Finset.univ.sup fun r ↦ N (c.1 r).centre), ⟨fun r ↦ ⟨(c.1 r).radius,
            ⟨(c.1 r).centre, A.monotone_space (le_max_of_le_right (Finset.le_sup
              (f := fun r ↦ N (c.1 r).centre) (Finset.mem_univ r))) (hN _)⟩, (c.1 r).radius_pos,
            (c.1 r).radius_add_norm_le, fun hs ↦ (c.1 r).radius_eq_one (hx₀ (congrArg Subtype.val
              (hs.elim ⟨x₀, A.monotone_space (le_max_left _ _) (hN x₀)⟩ 0)))⟩,
            fun r s h ↦ (LittleDisk.apart_iff _ _).2 (by
              have := (LittleDisk.apart_iff _ _).1 (c.2 h)
              exact this)⟩, rfl⟩
        · refine isOpen_iSup_iff.trans ⟨fun h n ↦ isOpen_coinduced.1 (h ⟨_, A.space_mem n⟩),
            fun h V ↦ isOpen_coinduced.2 ?_⟩
          obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional V.1).2 V.2.1
          have hn : V.1 ≤ A.space (S.sup N) := by
            rw [← hS]
            exact Submodule.span_le.2 fun x hx ↦ A.monotone_space (Finset.le_sup hx) (hN x)
          exact (h _).preimage (hmap (ι hn) j)
      refine ((hseq k).prod (IsSeqUnion.pi fun i ↦ hseq (js i))).continuous_iff.2 fun n ↦ ?_
      convert (hincl ⟨_, A.space_mem n⟩ _).comp (hcomp js) using 1
      exact funext fun p ↦ (hmc _ js p.1 p.2).symm
    relabel_refl _ := rfl
    relabel_trans _ _ _ := rfl
    one_comp c := by
      apply Subtype.ext; dsimp only [LittleDiskConfig.comp]; rw [Equiv.eq_comp_symm]; funext l
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.uniqueSigma_symm_apply,
        Equiv.symm_apply_apply]
      ext <;> simp only [LittleDisk.comp, one_mul, one_smul, add_zero]
    comp_one c := by
      apply Subtype.ext; dsimp only [LittleDiskConfig.comp]; rw [Equiv.eq_comp_symm]; funext i
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaUnique_symm_apply,
        Equiv.symm_apply_apply]
      ext <;> simp only [LittleDisk.comp, mul_one, smul_zero, zero_add]
    comp_assoc js ls c d e := by
      apply Subtype.ext; dsimp only [LittleDiskConfig.comp]; rw [Equiv.eq_comp_symm]; funext x
      obtain ⟨⟨i, y⟩, rfl⟩ := finSigmaFinEquiv.surjective x
      obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective y
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.sigmaCongrRight_apply, Equiv.sigmaAssoc, Equiv.coe_fn_symm_mk,
        Equiv.sigmaCongrLeft_apply]
      repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrRight_apply] |
        rw [Equiv.sigmaCongrLeft_apply])
      ext <;> simp only [LittleDisk.comp, smul_add, smul_smul, add_assoc, mul_assoc]
    comp_relabel_left e js c d := by
      apply Subtype.ext; dsimp only [LittleDiskConfig.comp]; rw [Equiv.eq_comp_symm]; funext x
      obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrLeft_apply])
    comp_relabel_right js js' τ c d := by
      apply Subtype.ext; dsimp only [LittleDiskConfig.comp]; rw [Equiv.eq_comp_symm]; funext x
      obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
      have key : ∀ (Y : Σ i, Fin (js' i)) (X : Σ i, Fin (js i)) i' l', Y = ⟨i', τ i' l'⟩ →
          X = ⟨i', l'⟩ → (c.1 Y.1).comp ((d Y.1).1 ((τ Y.1).symm Y.2)) =
            (c.1 X.1).comp ((d X.1).1 X.2) := by
        rintro _ _ i' l' rfl rfl; simp only [Equiv.symm_apply_apply]
      simp only [Function.comp_apply, Equiv.trans_apply]
      exact key _ _ i l (by simp only [Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply])
        (by simp only [Equiv.symm_apply_apply])
    action n :=
      { smul g c := LittleDiskConfig.map (𝒰.act g).toLinearIsometry c
        one_smul c := Subtype.ext (funext fun r ↦ LittleDisk.ext rfl (by
          change (𝒰.act 1).toLinearIsometry (c.1 r).centre = (c.1 r).centre
          simp only [map_one, LinearIsometryEquiv.coe_toLinearIsometry,
            LinearIsometryEquiv.coe_one, id_eq]))
        mul_smul g h c := Subtype.ext (funext fun r ↦ LittleDisk.ext rfl (by
          change (𝒰.act (g * h)).toLinearIsometry (c.1 r).centre =
            (𝒰.act g).toLinearIsometry ((𝒰.act h).toLinearIsometry (c.1 r).centre)
          simp only [map_mul, LinearIsometryEquiv.coe_toLinearIsometry,
            LinearIsometryEquiv.coe_mul, Function.comp_apply])) }
    continuous_smul n := continuous_prod_of_discrete_left.2 fun g ↦ continuous_iSup_dom.2 fun V ↦
      continuous_coinduced_dom.2 <| (hincl V n).comp (hmap
        { toLinearMap := (𝒰.act g).toLinearIsometry.toLinearMap.restrict fun x hx ↦ V.2.2 g x hx,
          norm_map' := fun x ↦ (𝒰.act g).norm_map x } n)
    smul_one g := Subtype.ext (funext fun _ ↦ LittleDisk.ext rfl (map_zero _))
    smul_relabel _ {_ _} _ _ := rfl
    smul_comp g {_} js c d := hmc _ js c d }

end GOperad
