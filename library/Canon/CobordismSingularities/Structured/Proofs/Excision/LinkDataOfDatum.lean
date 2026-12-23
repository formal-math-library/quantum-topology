import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkData
import Canon.CobordismSingularities.Structured.Proofs.Excision.StructureVectors
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Link
import Canon.Lemmas.Bordism.Higher.StructuredBoxBordism

/-!
# The laws of links for singularity data

A fibre read through a frame is, stratum by stratum, the cylinder on a closed double with a
structure on its part in the orthant.  This double is the one asked of the links read through
frames; near a radial coordinate zero a stratum is a cone, so that it has points with all radial
coordinates positive; and as the fibres are locally trivial, the links over nearby frames have
points near a given one.

## Main results

* `CobordismSingularities.Structured.Excision.mem_fibreLink_iff`: a representative is a frame with
  its preimages in the cylinder and the walls.
* `CobordismSingularities.Structured.Excision.isLinkData_ofShape`: the shape for excision of a
  singularity datum has the laws of links.
-/

open Bundle Set Canon.Bordism
open HigherBord (PBordSimplex extendZero boxFamily ExtSimplex Total verticalSpace)
open CobordismSingularities.Collar (LinkPiece orthantBundle slots sliceTime)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ}

/-! ### Manifolds without directions -/

/-- The underlying set of a manifold without directions. -/
def pieceSet {r e : ℕ} (σ : PBordSimplex r e 0 ![] 0) : Set (Fin r → ℝ) :=
  {x | (x, ![], ExtSimplex.vertex 0) ∈ σ.M}

/-- A point of a manifold without directions is given by its coordinates. -/
theorem mem_pieceSet_iff {r e : ℕ} {σ : PBordSimplex r e 0 ![] 0} (y : Total r 0 0) :
    y.1 ∈ pieceSet σ ↔ y ∈ σ.M := by
  have h : y = (y.1, ![], ExtSimplex.vertex 0) :=
    Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (ExtSimplex.eq_vertex_zero _))
  conv_rhs => rw [h]
  rfl

/-- The set of a manifold without directions is a submanifold, and its tangent cone spans the
vertical vectors. -/
theorem isSubmanifold_pieceSet {r e : ℕ} (σ : PBordSimplex r e 0 ![] 0) :
    HigherBord.IsSubmanifold e (pieceSet σ) ∧ ∀ x ∈ pieceSet σ, ∀ u,
      u ∈ Submodule.span ℝ (tangentConeAt ℝ (pieceSet σ) x) ↔
        (u, ![]) ∈ verticalSpace σ.M (x, ![], ExtSimplex.vertex 0) := by
  let L : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin 0 → ℝ) := ContinuousLinearMap.inl ℝ _ _
  let N : Set ((Fin r → ℝ) × (Fin 0 → ℝ)) := {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M}
  have hset : L ⁻¹' N = pieceSet σ := by
    ext x
    show (x, (0 : Fin 0 → ℝ), _) ∈ σ.M ↔ _
    rw [Subsingleton.elim (0 : Fin 0 → ℝ) ![]]
    rfl
  have hL : Function.Surjective L := fun y ↦ ⟨y.1, Prod.ext rfl (Subsingleton.elim _ _)⟩
  have heq : ∀ x ∈ pieceSet σ, ∃ (c : ℕ) (F : (Fin r → ℝ) × (Fin 0 → ℝ) → Fin c → ℝ),
      c + e = r ∧ HigherBord.IsLocalEquation N (L x) F ∧
        ∀ y, ∃ u, fderiv ℝ F (L x) (L u) = y := fun x hx ↦ by
    obtain ⟨c, F, hc, hF⟩ := σ.isSubmanifold_base (L x) (show x ∈ L ⁻¹' N from hset ▸ hx)
    refine ⟨c, F, by simpa using hc, hF, fun y ↦ ?_⟩
    obtain ⟨v, rfl⟩ := hF.2.1 y
    obtain ⟨u, rfl⟩ := hL v
    exact ⟨u, rfl⟩
  refine ⟨fun x hx ↦ ?_, fun x hx u ↦ ?_⟩
  · obtain ⟨c, F, hc, hF, hs⟩ := heq x hx
    exact ⟨c, F ∘ L, by simpa using hc, hset ▸ hF.comp_linear L hs⟩
  · obtain ⟨c, F, hc, hF, hs⟩ := heq x hx
    have hxN : L x ∈ N := (Set.ext_iff.1 hset x).2 hx
    rw [← HigherBord.coe_tangentSpace_eq_tangentConeAt (hset ▸ hF.comp_linear L hs) hx,
      Submodule.span_eq, ← hset,
      HigherBord.tangentSpace_preimage_linear L hxN hF hs,
      σ.verticalSpace_eq_tangentSpace (M := N) ?_ hx]
    · show L u ∈ HigherBord.tangentSpace N (L x) ↔ (u, ![]) ∈ HigherBord.tangentSpace N (x, ![])
      rw [show L u = (u, ![]) from Prod.ext rfl (Subsingleton.elim _ _),
        show L x = (x, ![]) from Prod.ext rfl (Subsingleton.elim _ _)]
    · ext y
      show _ ↔ (y.1, y.2.1, ExtSimplex.vertex 0) ∈ σ.M
      rw [← ExtSimplex.eq_vertex_zero y.2.2]

/-! ### Fibres read through frames -/

variable {X : StructuredShape n k} {i : Fin k}

/-- **The double of a stratum of a fibre.**  Read through a frame it is the cylinder, in the box of
a link, on a closed double with a structure on its part in the orthant. -/
theorem exists_linkPiece_frameCylinder
    {α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber} (hin : (i : ℕ) < n)
    (h : X.IsLinkFibre i α) (j : Fin ((i : ℕ) + 1)) :
    ∃ (r : ℕ) (P : LinkPiece (EuclideanSpace ℝ (Fin (n - j)))
      (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Fiber r (i - j) (i - j)
        (n - (i + 1))),
      X.frameCylinder i α j = P.graph i ∩
        {z | (∀ a : Fin n, (a : ℕ) < i → z.1.1.2.1 a = 1 / 2) ∧
          z.1.1.2 ∈ boxFamily (linkIntervals n i)} := by
  obtain ⟨r, σ, -, hσ⟩ := h.1 j
  obtain ⟨hI, hsym, hG⟩ := hσ 0
  have hG' : Collar.IsFramedPart (σ 0) ((i : ℕ) - j) (X.frameCylinder i α j) := hG
  have hinv : ∀ z ∈ X.frameCylinder i α j, ∀ t : Fin n → ℝ,
      (∀ a : Fin n, (a : ℕ) < i → t a = 1 / 2) → (t, z.1.1.2.2) ∈ boxFamily (σ 0).I →
        ((((z.1.1.1, t, z.1.1.2.2), z.1.2), z.2) : (X.truncate i i.isLt.le).Graph j 0) ∈
          X.frameCylinder i α j := fun z hz t ht hbox ↦ ⟨hI ▸ hbox, ht, hz.2.2⟩
  have hD : Collar.IsCylinder (σ 0) i (sliceTime n i) := by
    refine Collar.isCylinder_of_isFramedPart hsym hG' (fun z hz ↦ hz.2.1) hinv
      (fun a ha ↦ if_neg ha.ne) (fun s ↦ ?_) hin (fun s ↦ ⟨0, ?_⟩)
    · rw [hI]
      exact Collar.sliceTime_mem_box i s
    · rw [hI]
      simp [linkIntervals, sliceTime, upperInterval]
      norm_num
  have hj := j.2
  obtain ⟨P, hP⟩ := Collar.exists_linkPiece_cylinder (e := (i : ℕ) - j)
    (m := n - ((i : ℕ) + 1)) (by omega) (by omega) hD hsym hG' hinv
  rw [hI] at hP
  exact ⟨r + i, P, hP⟩

/-- A representative over a point of a link has the preimages of its frame at the time of the
slice. -/
theorem isVecAt_of_mem_fibreLink {α : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber}
    {j : Fin ((i : ℕ) + 1)} {e : ℕ → ℝ}
    {R : StratumRep (ofShape X) (j.castLE (Nat.succ_le_succ i.isLt.le))}
    (h : (e, R) ∈ fibreLink X i α j) :
    IsVecAt (X.frameCylinder i α j) (e, (sliceTime n i, ExtSimplex.vertex 0)) R.frame R.vec := by
  obtain ⟨h0, -, hr⟩ := h
  refine ⟨?_, fun d ↦ ?_⟩
  · obtain ⟨b, v, hd, hlink⟩ := hr 0
    exact ⟨((((e, (sliceTime n i, ExtSimplex.vertex 0)), (_, linkDirection n i b v)), _)),
      ⟨Collar.sliceTime_mem_box i _, fun d hd ↦ if_neg hd.ne, b, v, rfl, hlink⟩, rfl, rfl⟩
  · split_ifs with hd
    · obtain ⟨b, v, h₂, hlink⟩ := hr (Pi.single ⟨d, hd⟩ 1)
      simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h₂ hlink
      exact ⟨Collar.sliceTime_mem_box i _, fun d hd ↦ if_neg hd.ne, b, v, h₂, hlink⟩
    · exact h0 d (not_lt.1 hd)

/-- **A representative over a point of a link** is a frame with its preimages in the cylinder
over the point, and the walls of the link read through them. -/
theorem mem_fibreLink_iff {α : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber}
    (h : X.IsLinkFibre i α) {j : Fin ((i : ℕ) + 1)} {e : ℕ → ℝ}
    {R : StratumRep (ofShape X) (j.castLE (Nat.succ_le_succ i.isLt.le))} :
    (e, R) ∈ fibreLink X i α j ↔
      (∃ q : HigherBord.TotalInf n 0, q.1 = e ∧
        IsVecAt (X.frameCylinder i α j) q R.frame R.vec) ∧
      R.walls = fibreWalls X i α.proj e j R.vec := by
  constructor
  · exact fun hR ↦ ⟨⟨_, rfl, isVecAt_of_mem_fibreLink hR⟩, hR.2.1⟩
  · obtain ⟨⟨a₀, β⟩, vec, walls⟩ := R
    rintro ⟨⟨q, rfl, hq⟩, hw⟩
    obtain ⟨r, σ, -, hσ⟩ := h.1 j
    refine ⟨fun d hd ↦ ?_, hw, fun a ↦ ?_⟩
    · have h₁ := hq.2 d
      rwa [dif_neg hd.not_gt] at h₁
    · have hrepr : ∀ i, β.repr (∑ q, a q • β q) i = a i :=
        congrFun (eq_of_sum_smul_eq β (β.sum_repr _))
      let w : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Fiber a₀ := ∑ q, a q • β q
      obtain ⟨-, -, b, v, hd, hlink⟩ := (hq.mem_iff (hσ 0).2.2
        (∑ q, a q • vec (q.castLE (Nat.sub_le _ _))) ⟨a₀, w⟩).2
          ⟨w, rfl, Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) (hrepr i).symm⟩
      exact ⟨b, v, hd, hlink⟩

/-- Every point of a fibre has a representative. -/
theorem exists_mem_fibreLink {α : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber}
    (h : X.IsLinkFibre i α) {j : Fin ((i : ℕ) + 1)} {z : (X.truncate i i.isLt.le).Graph j 0}
    (hz : z ∈ X.frameCylinder i α j) : ∃ R, (z.1.1.1, R) ∈ (ofShape X).link i α j := by
  obtain ⟨r, σ, -, hσ⟩ := h.1 j
  obtain ⟨β⟩ := OrthonormalFrameB.nonempty_orthonormalBasis
    (E := (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Fiber) (n := n - (j : ℕ)) z.2.proj
  obtain ⟨v, hv⟩ := exists_isVecAt (hσ 0).2.2 hz ⟨z.2.proj, β⟩ rfl
  exact ⟨⟨⟨z.2.proj, β⟩, v, fibreWalls X i α.proj z.1.1.1 j v⟩,
    (mem_fibreLink_iff h).2 ⟨⟨_, rfl, hv⟩, rfl⟩⟩

/-- Two representatives of one point differ by a rotation. -/
theorem exists_smul_fibreLink {α : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber}
    (h : X.IsLinkFibre i α) {j : Fin ((i : ℕ) + 1)} {e : ℕ → ℝ}
    {R R' : StratumRep (ofShape X) (j.castLE (Nat.succ_le_succ i.isLt.le))}
    (hR : (e, R) ∈ fibreLink X i α j) (hR' : (e, R') ∈ fibreLink X i α j) :
    ∃ g : Matrix.orthogonalGroup
        (Fin (n - (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)))) ℝ, g • R = R' := by
  obtain ⟨r, σ, -, hσ⟩ := h.1 j
  obtain ⟨⟨a, β⟩, vec, walls⟩ := R
  obtain ⟨⟨a', β'⟩, vec', walls'⟩ := R'
  obtain ⟨z, hz, hzq, hza⟩ := (isVecAt_of_mem_fibreLink hR).1
  obtain ⟨z', hz', hzq', hza'⟩ := (isVecAt_of_mem_fibreLink hR').1
  obtain rfl : a = a' := (hza.symm.trans (Extend.proj_eq (h.1 j) (0 : Fin 1) hz hz'
    (hzq.trans hzq'.symm))).trans hza'
  refine ⟨frameMatrix β β', ?_⟩
  have hf : ((ofShape X).action _).smul (frameMatrix β β') ⟨a, β⟩ = ⟨a, β'⟩ := by
    show (⟨a, rotateBasis (frameMatrix β β') β⟩ : OrthonormalFrameB _ _) = ⟨a, β'⟩
    rw [rotateBasis_frameMatrix]
  have hg := smul_mem_fibreLink X α (frameMatrix β β') hR
  have hv : IsVecAt (X.frameCylinder i α j) (e, (sliceTime n i, ExtSimplex.vertex 0))
      (((ofShape X).action _).smul (frameMatrix β β') ⟨a, β⟩) (padSMul (frameMatrix β β') vec) :=
    isVecAt_of_mem_fibreLink hg
  have hvec : padSMul (frameMatrix β β') vec = vec' :=
    IsVecAt.unique (hσ 0).2.2 (hf ▸ hv) (isVecAt_of_mem_fibreLink hR')
  refine Rep.ext hf hvec (hg.2.1.trans ?_)
  exact (congrArg (fibreWalls X i α.proj e j) hvec).trans hR'.2.1.symm

variable {α : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber}
  {j : Fin ((i : ℕ) + 1)} {r : ℕ}
  {P : LinkPiece (EuclideanSpace ℝ (Fin (n - j)))
    (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Fiber r (i - j) (i - j) (n - (i + 1))}

/-- The vectors at a point of a link spanned by a representative are those of its double, with
the times of the cylinder on it. -/
theorem mem_span_range_vec_iff (hf : X.IsLinkFibre i α)
    (hP : X.frameCylinder i α j = P.graph i ∩
      {z | (∀ a : Fin n, (a : ℕ) < i → z.1.1.2.1 a = 1 / 2) ∧
        z.1.1.2 ∈ boxFamily (linkIntervals n i)})
    {x : Fin r → ℝ} {R : StratumRep (ofShape X) (j.castLE (Nat.succ_le_succ i.isLt.le))}
    (h : (extendZero r x, R) ∈ fibreLink X i α j) (U : Ambient n) :
    U ∈ Submodule.span ℝ (range R.vec) ↔ ∃ (u : Fin r → ℝ)
      (t : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1) + 1))),
      (u, ![]) ∈ verticalSpace P.toPBord.M (x, ![], ExtSimplex.vertex 0) ∧
        U = (extendZero r u, slots i t) := by
  obtain ⟨⟨a₀, β⟩, vec, walls⟩ := R
  have hv := isVecAt_of_mem_fibreLink h
  obtain ⟨r', σ, -, hσ⟩ := hf.1 j
  have hG : IsBundleGraph (σ 0) _ (X.frameCylinder i α j) := (hσ 0).2.2
  have hsplit : ∀ c : Fin n → ℝ, ∑ d, c d • vec d = ∑ q : Fin (n - (j : ℕ)),
      c (q.castLE (Nat.sub_le _ _)) • vec (q.castLE (Nat.sub_le _ _)) := fun c ↦
    (Fintype.sum_of_injective (Fin.castLE (Nat.sub_le n (j : ℕ))) (Fin.castLE_injective _)
      (fun q ↦ c (q.castLE (Nat.sub_le _ _)) • vec (q.castLE (Nat.sub_le _ _)))
      (fun d ↦ c d • vec d) (fun d hd ↦ by
        rw [show vec d = 0 from h.1 d (le_of_not_gt fun hlt ↦ hd ⟨⟨d, hlt⟩, rfl⟩), smul_zero])
      fun _ ↦ rfl).symm
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    let w : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Fiber a₀ :=
      ∑ q : Fin (n - (j : ℕ)), c (q.castLE (Nat.sub_le _ _)) • β q
    have hrepr : ∀ q, β.repr w q = c (q.castLE (Nat.sub_le _ _)) :=
      congrFun (eq_of_sum_smul_eq β (β.sum_repr _))
    have hz := (hv.mem_iff hG (∑ d, c d • vec d) ⟨a₀, w⟩).2 ⟨w, rfl,
      (hsplit c).trans (Finset.sum_congr rfl fun q _ ↦ congrArg (· • _) (hrepr q).symm)⟩
    rw [hP] at hz
    obtain ⟨⟨q, t, hx, hu, ht, -⟩, -⟩ := hz
    refine ⟨q.1.2.1, t, ?_, Prod.ext hu ht⟩
    have hq : q.1.1 = (x, ![], ExtSimplex.vertex 0) := Prod.ext
      (HigherBord.extendZero_injective r hx.symm)
      (Prod.ext (Subsingleton.elim _ _) (ExtSimplex.eq_vertex_zero _))
    rw [← hq, show (q.1.2.1, ![]) = q.1.2 from Prod.ext rfl (Subsingleton.elim _ _)]
    exact q.2.1.2
  · rintro ⟨u, t, hu, rfl⟩
    obtain ⟨z, hz, hzq, -⟩ := hv.1
    rw [hP] at hz
    obtain ⟨⟨q₀, t₀, hx, -⟩, -⟩ := hz
    have hq : q₀.1.1 = (x, ![], ExtSimplex.vertex 0) := Prod.ext
      (HigherBord.extendZero_injective r (hx.symm.trans (congrArg Prod.fst hzq)))
      (Prod.ext (Subsingleton.elim _ _) (ExtSimplex.eq_vertex_zero _))
    let q : orthantBundle P.toPBord.M ((i : ℕ) - j) :=
      ⟨((x, ![], ExtSimplex.vertex 0), (u, ![])), ⟨hq ▸ q₀.2.1.1, hu⟩, hq ▸ q₀.2.2⟩
    have hmem : ((((extendZero r x, (sliceTime n i, ExtSimplex.vertex 0)),
        (extendZero r u, slots i t)), P.total q t) : (X.truncate i i.isLt.le).Graph j 0) ∈
          X.frameCylinder i α j := by
      rw [hP]
      exact ⟨⟨q, t, rfl, rfl, rfl, rfl⟩, fun a ha ↦ if_neg ha.ne,
        Collar.sliceTime_mem_box i _⟩
    obtain ⟨w, -, hw⟩ := (hv.mem_iff hG _ _).1 hmem
    refine ⟨fun d ↦ if hd : (d : ℕ) < n - (j : ℕ) then β.repr w ⟨d, hd⟩ else 0, ?_⟩
    rw [hsplit, hw]
    exact Finset.sum_congr rfl fun q _ ↦ congrArg (· • _) (dif_pos q.isLt)

/-- The double of a stratum of a fibre is a double of the stratum of the link read through the
frame. -/
theorem isLinkDouble_pieceSet (hin : (i : ℕ) < n)
    (hf : X.IsLinkFibre i α)
    (hP : X.frameCylinder i α j = P.graph i ∩
      {z | (∀ a : Fin n, (a : ℕ) < i → z.1.1.2.1 a = 1 / 2) ∧
        z.1.1.2 ∈ boxFamily (linkIntervals n i)}) :
    IsLinkDouble (ofShape X) i α j (pieceSet P.toPBord) where
  isSubmanifold := (isSubmanifold_pieceSet P.toPBord).1
  isCompact := by
    have h : pieceSet P.toPBord = Prod.fst '' P.toPBord.M := Set.ext fun x ↦
      ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨y, hy, e⟩ ↦ e ▸ (mem_pieceSet_iff y).2 hy⟩
    exact h ▸ P.isCompact.image continuous_fst
  symmetric x hx p hp := P.isSymmetric _ hx p hp
  exists_link_iff e := by
    refine ⟨fun ⟨R, h⟩ ↦ ?_, ?_⟩
    · obtain ⟨z, hz, hzq, -⟩ := (isVecAt_of_mem_fibreLink h).1
      rw [hP] at hz
      obtain ⟨⟨q, t, hx, -⟩, -⟩ := hz
      exact ⟨q.1.1.1, (mem_pieceSet_iff _).2 q.2.1.1, q.2.2,
        hx.symm.trans (congrArg Prod.fst hzq)⟩
    · rintro ⟨x, hx, hpos, rfl⟩
      let q : orthantBundle P.toPBord.M ((i : ℕ) - j) :=
        ⟨((x, ![], ExtSimplex.vertex 0), 0), ⟨hx, Submodule.zero_mem _⟩, hpos⟩
      refine exists_mem_fibreLink hf (z := ((((extendZero r x, (sliceTime n i,
        ExtSimplex.vertex 0)), (extendZero r q.1.2.1,
          slots i (0 : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1) + 1))))), P.total q 0))) ?_
      rw [hP]
      exact ⟨⟨q, 0, rfl, rfl, rfl, rfl⟩, fun a ha ↦ if_neg ha.ne,
        Collar.sliceTime_mem_box i _⟩
  mem_span_iff e R h x hx he U := by
    subst he
    rw [mem_span_range_vec_iff hf hP h]
    have htan := (isSubmanifold_pieceSet P.toPBord).2 x hx
    constructor
    · rintro ⟨u, t, hu, rfl⟩
      exact ⟨⟨u, (htan u).2 hu, rfl⟩, fun d hd ↦ Collar.slots_apply_lt t hd⟩
    · rintro ⟨⟨u, hu, hU⟩, hlow⟩
      have hdm : (i : ℕ) + (n - ((i : ℕ) + 1) + 1) = n := by omega
      exact ⟨u, Collar.unslots hdm U.2, (htan u).1 hu,
        Prod.ext hU (Collar.slots_unslots hdm _ hlow).symm⟩

/-- Near a radial coordinate zero of a point of a stratum of a fibre lies a point with this
coordinate positive and the others unchanged. -/
theorem exists_update_mem_frameCylinder
    {α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber}
    (hf : X.IsLinkFibre i α) {z : (X.truncate i i.isLt.le).Graph j 0}
    (hz : z ∈ X.frameCylinder i α j) {p : ℕ} (hp : p < (i : ℕ) - j) (h0 : z.1.1.1 p = 0) :
    ∃ a > (0 : ℝ), ∃ z' ∈ X.frameCylinder i α j, z'.1.1.1 = Function.update z.1.1.1 p a := by
  obtain ⟨i', hi'⟩ : ∃ i' : Fin (i : ℕ), radialCoord i i' = p :=
    ⟨⟨(i : ℕ) - (p + 1), by omega⟩, show (i : ℕ) - ((i : ℕ) - (p + 1) + 1) = p by omega⟩
  obtain ⟨j', hj'⟩ : ∃ j' : Fin ((i' : ℕ) + 1), j'.castLE (Nat.succ_le_succ i'.isLt.le) = j :=
    ⟨⟨j, by unfold radialCoord at hi'; omega⟩, rfl⟩
  subst hi' hj'
  obtain ⟨ε, -, hpos, hε⟩ := hf.2.2.2.1 i' j' 0
  obtain ⟨ι, hW, -, -, hproj, -⟩ := hf.2.2.1 i' j' 0
  have hb : z.1.1.2 ∈ boxFamily (linkIntervals n i) := hz.1
  obtain ⟨zS, hS, zE, hE, pv, hpv, a, b, -, hv, h₁, h₂, h₃⟩ :=
    (hε z (h0 ▸ hpos _ hb)).1 hz
  have hpv0 : pv.1 (radialCoord i i') = 0 := by
    obtain ⟨s, hs, he⟩ := (Set.ext_iff.1 hW _).1 hpv
    obtain rfl : ι s = pv := congrArg Prod.snd he
    exact (hproj s hs).2.2.1
  have hpt : z.1.1.1 = Pi.single (radialCoord i i') a + pv.1 := congrArg Prod.fst h₁
  have ht : z.1.1.2 = zS.1.1.2 := (Prod.ext_iff.1 h₁).2
  have ha : a = 0 := by
    have := congrFun hpt (radialCoord i i')
    simpa [hpv0, h0] using this.symm
  have hc : 0 < ε z.1.1.2 / 2 := half_pos (hpos _ hb)
  refine ⟨_, hc, (((Pi.single (radialCoord i i') (ε z.1.1.2 / 2) + pv.1, z.1.1.2), z.1.2), z.2),
    (hε _ ?_).2 ⟨zS, hS, zE, hE, pv, hpv, _, b, hc.le, hv, Prod.ext rfl ht, h₂, h₃⟩, ?_⟩
  · show (Pi.single (radialCoord i i') (ε z.1.1.2 / 2) + pv.1 : ℕ → ℝ) (radialCoord i i') < _
    simpa [hpv0] using hpos _ hb
  · funext q
    by_cases hq : q = radialCoord i i'
    · subst hq
      simp [hpv0]
    · simp [hq, hpt]

/-- Near a point of a link the links over the nearby frames have points. -/
theorem eventually_exists_mem_fibreLink (hf : ∀ α', X.IsLinkFibre i α') (hB : X.IsLinkBundle i)
    {e : ℕ → ℝ} {R : StratumRep (ofShape X) (j.castLE (Nat.succ_le_succ i.isLt.le))}
    (hR : (e, R) ∈ fibreLink X i α j) {U : Set (ℕ → ℝ)} (hU : U ∈ 𝓝 e) :
    ∀ᶠ α' in 𝓝 α, ∃ e' ∈ U, ∃ R', (e', R') ∈ (ofShape X).link i α' j := by
  obtain ⟨V, w, -, hVo, hαV, -, htriv, -⟩ := hB.2.2.2 α.proj
  obtain ⟨h, g, hc, -, hinv, -⟩ := htriv j
  obtain ⟨b, v, -, hlink⟩ := hR.2.2 0
  obtain ⟨u, hq⟩ : ∃ u, (α.proj, (e, u)) ∈ X.linkVectors i j := ⟨_, _, hlink, rfl⟩
  obtain ⟨hgq, hhg⟩ := (hinv _ hαV).2 _ hq
  have hproj : ContinuousAt (fun α' : OrthonormalFrameB (n - (i.succ : ℕ))
      (X.bundle i.succ).Fiber ↦ α'.proj) α :=
    OrthonormalFrameB.continuous_proj.continuousAt
  have hnhds : ∀ᶠ x in 𝓝 α.proj, x ∈ V ∧ (h (x, g (α.proj, (e, u)))).1 ∈ U := by
    have hx : ContinuousWithinAt (fun x ↦ (h (x, g (α.proj, (e, u)))).1) V α.proj :=
      (continuous_fst.comp_continuousOn (hc.comp ((continuous_id.prodMk continuous_const
        ).continuousOn) fun x hx ↦ ⟨hx, hgq⟩)) _ hαV
    exact (Filter.eventually_mem_set.2 (hVo.mem_nhds hαV)).and
      ((hx.continuousAt (hVo.mem_nhds hαV)).preimage_mem_nhds (hhg.symm ▸ hU))
  filter_upwards [hproj.eventually hnhds] with α' hα'
  obtain ⟨zE, hzE, he⟩ := ((hinv _ hα'.1).1 _ hgq).1
  obtain ⟨v', hv'⟩ := Extend.mk_repr_symm_repr (α := α') (congrArg Prod.fst he :)
  obtain ⟨R', hR'⟩ := exists_mem_fibreLink (hf α')
    (z := ((((zE.1.1.1, (sliceTime n i, ExtSimplex.vertex 0)),
      (zE.1.1.2, linkDirection n i zE.1.2.1 v')), zE.2)))
    ⟨Collar.sliceTime_mem_box i _, fun d hd ↦ if_neg hd.ne, _, v', rfl, by
      show ((zE.1.1, (zE.1.2.1, _)), zE.2) ∈ X.link i j
      rw [← hv']
      exact hzE⟩
  exact ⟨_, hα'.2, R', (congrArg (fun q ↦ q.2.1) he :) ▸ hR'⟩

/-- **The laws of links for data.**  The links of a singularity datum, read through frames, have
the laws of links. -/
theorem isLinkData_ofShape (X : StructuredSingularityDatum n k) :
    IsLinkData (ofShape X.toStructuredShape) := by
  have hin : ∀ i : Fin k, (i : ℕ) < n := fun i ↦ i.isLt.trans_le X.length_le
  refine ⟨fun i f j ↦ ?_, fun i f j ↦ ?_, fun i f j e r h ↦ h.1, fun i f j e r r' h h' ↦ ?_,
    fun j g f hg ↦ ?_, fun i f j e r h U hU ↦
      eventually_exists_mem_fibreLink (X.isLink i) (X.isLinkBundle i) h hU⟩
  · obtain ⟨r, P, hP⟩ := exists_linkPiece_frameCylinder (hin i) (X.isLink i f) j
    exact ⟨r, _, isLinkDouble_pieceSet (hin i) (X.isLink i f) hP⟩
  · rintro ⟨⟨e, R⟩, h⟩
    obtain ⟨r, P, hP⟩ := exists_linkPiece_frameCylinder (hin i) (X.isLink i f) j
    have hM := isLinkDouble_pieceSet (hin i) (X.isLink i f) hP
    classical
    suffices H : ∀ c e, (∃ R, (e, R) ∈ (ofShape X.toStructuredShape).link i f j) →
        ((Finset.range ((i : ℕ) - j)).filter fun p ↦ e p = 0).card = c →
          ∃ e' R', (e', R') ∈ (ofShape X.toStructuredShape).link i f j ∧
            ∀ p < (i : ℕ) - j, 0 < e' p from H _ e ⟨R, h⟩ rfl
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      rintro e ⟨R, h⟩ rfl
      have hnn : ∀ p < (i : ℕ) - j, 0 ≤ e p := fun p hp ↦ by
        obtain ⟨x, -, hpos, rfl⟩ := (hM.exists_link_iff e).1 ⟨R, h⟩
        unfold extendZero
        split
        · exact hpos _ hp
        · exact le_rfl
      by_cases hall : ∀ p < (i : ℕ) - j, 0 < e p
      · exact ⟨e, R, h, hall⟩
      simp only [not_forall, not_lt, exists_prop] at hall
      obtain ⟨p, hp, hle⟩ := hall
      have h0 : e p = 0 := le_antisymm hle (hnn p hp)
      obtain ⟨b, v, hbox, hlink⟩ := h.2.2 0
      obtain ⟨a, ha, z', hz', hz'e⟩ := exists_update_mem_frameCylinder (X.isLink i f)
        (z := ((((e, (sliceTime n i, ExtSimplex.vertex 0)), (_, linkDirection n i b v)), _)))
        ⟨Collar.sliceTime_mem_box i _, fun d hd ↦ if_neg hd.ne, b, v, rfl, hlink⟩ hp h0
      refine ih _ (Finset.card_lt_card ?_) _
        (hz'e ▸ exists_mem_fibreLink (X.isLink i f) hz') rfl
      refine Finset.ssubset_iff_of_subset (fun q hq ↦ ?_) |>.2
        ⟨p, by simp [hp, h0], by simp [ha.ne']⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
      by_cases hqp : q = p
      · subst hqp
        simp [ha.ne'] at hq
      · simpa [hqp] using hq
  · exact exists_smul_fibreLink (X.isLink i f) h h'
  · obtain ⟨a, β⟩ := f
    refine rotateBasis_injective β ((eq_of_heq (TotalSpace.mk.inj (hg : _)).2).trans ?_)
    exact (rotateBasis_one β).symm

end CobordismSingularities.Structured.Excision
