/-
Naturality of structure cells along transported weights.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Faces
import Canon.Lemmas.BordismPresentation.Signature.Laws.CorrectMap
import Canon.Lemmas.BordismPresentation.Signature.Laws.HorizontalAssoc
import Canon.Lemmas.BordismPresentation.Signature.Stacked
import Canon.Lemmas.BordismPresentation.Signature.Transport

/-!
# Naturality squares

Let a diffeomorphism of the bordisms of `l` and `r` transport the weights and move the source by
`α` and the target by `β`, let `a` join each point of the source of `l` to its image under `α`
and `b` each point of the target to its image under `β`.  If stacking `a` or `b` keeps the
weights, and the two stacks `l` then `b`, `a` then `r` have one class of bordisms, then they have
one class.  This is the naturality of the associator in the bicategory of cells with bounding
manifolds.

## Main definitions

* `BordismPresentation.Signature.JoinsEnds W α`.

## Main results

* `BordismPresentation.Signature.joinsEnds_of_mk_eq_ofDiffeo`.
* `BordismPresentation.Signature.mk_eq_mk_of_transports_square`.
* `BordismPresentation.Signature.mk_eq_mk_of_transports_cylinders`: the classes of bordisms need
  not be assumed equal.
* `BordismPresentation.Signature.horizontal_assoc_natural`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

section Ends

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The bordism `W` joins each point `s` of its source to the point `α s` of its target by a
component, and every component meets the source. -/
def JoinsEnds (W : TwoBordism S T) (α : S.carrier → T.carrier) : Prop :=
  (∀ s, W.sourceCollar (Manifold.halfLineMk 0, s) ∈
      connectedComponent (W.targetCollar (Manifold.halfLineMk 0, α s))) ∧
    ∀ w, ∃ s, W.sourceCollar (Manifold.halfLineMk 0, s) ∈ connectedComponent w

/-- A bordism in the class of a mapping cylinder joins the ends by that map. -/
theorem joinsEnds_of_mk_eq_ofDiffeo {W : TwoBordism S T} {p : CollarDiffeo S T}
    (h : Class.mk W = Class.ofDiffeo p) : JoinsEnds W p := by
  obtain ⟨ξ, -, ε, hε, hs, ht, -, -⟩ := Class.mk_eq_mk_iff.1 h.symm
  have h0 : ∀ {X : Type} (q : X), ((Manifold.halfLineMk 0, q) :
      EuclideanHalfSpace 1 × X).1.1 0 < ε := fun q =>
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε
  have hsrc : ∀ s, ξ ((0 : Icc (0 : ℝ) 1), s) = W.sourceCollar (Manifold.halfLineMk 0, s) :=
    fun s => (congrArg ξ (cylinderInCollar_zero s).symm).trans (hs _ (h0 s))
  have htgt : ∀ s, ξ ((1 : Icc (0 : ℝ) 1), s) = W.targetCollar (Manifold.halfLineMk 0, p s) := by
    intro s
    refine (congrArg ξ ?_).trans (ht _ (h0 (p s)))
    show _ = cylinderOutCollar _ (Manifold.halfLineMk 0, p.toDiffeomorph.symm (p s))
    rw [show p.toDiffeomorph.symm (p s) = s from p.toDiffeomorph.symm_apply_apply s,
      cylinderOutCollar_zero]
  have hline : ∀ (s : S.carrier) (u v : Icc (0 : ℝ) 1),
      ξ (u, s) ∈ connectedComponent (ξ (v, s)) := fun s u v =>
    mem_connectedComponent_map (f := fun t : Icc (0 : ℝ) 1 => ξ (t, s))
      (ξ.continuous.comp (continuous_id.prodMk continuous_const))
      (PreconnectedSpace.connectedComponent_eq_univ v ▸ mem_univ u)
  refine ⟨fun s => ?_, fun w => ?_⟩
  · rw [← hsrc, ← htgt]
    exact hline s 0 1
  · obtain ⟨⟨u, s⟩, rfl⟩ := ξ.surjective w
    exact ⟨s, hsrc s ▸ hline s 0 u⟩

end Ends

variable {A B : Obj} {f g f' g' : Hom A B} {l : TwoHom f g} {r : TwoHom f' g'}
  {a : TwoHom f f'} {b : TwoHom g g'} {z z' : TwoHom f g'}
  {j₁ : l.bordism.carrier → z.bordism.carrier} {j₂ : b.bordism.carrier → z.bordism.carrier}
  {i₁ : l.bounding.carrier → z.bounding.carrier} {i₂ : b.bounding.carrier → z.bounding.carrier}
  {j₁' : a.bordism.carrier → z'.bordism.carrier} {j₂' : r.bordism.carrier → z'.bordism.carrier}
  {i₁' : a.bounding.carrier → z'.bounding.carrier}
  {i₂' : r.bounding.carrier → z'.bounding.carrier}

/-- **Naturality square.** -/
theorem mk_eq_mk_of_transports_square (hdet : WeightsDetermine A B)
    {ψ : l.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      r.bordism.carrier}
    (hψ : l.bordism.orientation.Preserves r.bordism.orientation ψ)
    {Φ : l.bounding.carrier → r.bounding.carrier} (htr : Transports l r ψ Φ)
    {α : f.bordism.carrier → f'.bordism.carrier} {β : g.bordism.carrier → g'.bordism.carrier}
    {ε : ℝ} (hε : 0 < ε)
    (hsrc : ∀ p : EuclideanHalfSpace 1 × f.bordism.carrier, p.1.1 0 < ε →
      ψ (l.bordism.sourceCollar p) = r.bordism.sourceCollar (p.1, α p.2))
    (htgt : ∀ p : EuclideanHalfSpace 1 × g.bordism.carrier, p.1.1 0 < ε →
      ψ (l.bordism.targetCollar p) = r.bordism.targetCollar (p.1, β p.2))
    (hin : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
      ψ (l.bordism.inCollar p) = r.bordism.inCollar p)
    (hout : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < ε →
      ψ (l.bordism.outCollar p) = r.bordism.outCollar p)
    (ha : JoinsEnds a.bordism α) (hb : JoinsEnds b.bordism β)
    (hz : IsStackedGluing l b z j₁ j₂ i₁ i₂) (hz' : IsStackedGluing a r z' j₁' j₂' i₁' i₂')
    (hl : Transports l z j₁ i₁) (hr : Transports r z' j₂' i₂')
    (hclass : Class.mk z.bordism = Class.mk z'.bordism) :
    TwoClass.mk z = TwoClass.mk z' := by
  obtain ⟨χ₀, hχ₀, δ, hδ, cs, ct, ci, co⟩ := Class.mk_eq_mk_iff.1 hclass
  obtain ⟨⟨hv, ⟨e₁, he₁, vs⟩, ⟨e₂, he₂, vt⟩, -⟩, hk, -⟩ := hz
  obtain ⟨⟨hv', ⟨e₁', he₁', vs'⟩, ⟨e₂', he₂', vt'⟩, -⟩, hk', -⟩ := hz'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e₃, he₃, hM₁, -, hN₁, -⟩ := hk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e₃', he₃', -, hM₂', -, hN₂'⟩ := hk'
  have h0 : ∀ {X : Type} {d : ℝ}, 0 < d → ∀ q : X,
      ((Manifold.halfLineMk 0, q) : EuclideanHalfSpace 1 × X).1.1 0 < d := fun hd q =>
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hd
  have flip : ∀ {X : Type} [TopologicalSpace X] {x y : X},
      x ∈ connectedComponent y → y ∈ connectedComponent x := fun h =>
    connectedComponent_eq h ▸ mem_connectedComponent
  have hside : ∀ {X : Type} [TopologicalSpace X] {M : ClosedOrientedManifold 1}
      {c : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier → X}, Continuous c →
      ∀ (k k' : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (q : (BordismB.cylinder M).carrier),
        c (Manifold.halfLineMk 0, Unoriented.BordismB.cylinderMap M.forget k q) ∈
          connectedComponent
            (c (Manifold.halfLineMk 0, Unoriented.BordismB.cylinderMap M.forget k' q)) := by
    intro X _ M c hc k k' q
    exact mem_connectedComponent_map (f := fun u : Icc (0 : ℝ) 1 => c (Manifold.halfLineMk 0,
        (cylinderDiffeomorph M).symm (u, (cylinderDiffeomorph M q).2)))
      (hc.comp (continuous_const.prodMk ((cylinderDiffeomorph M).symm.continuous.comp
        (continuous_id.prodMk continuous_const))))
      (PreconnectedSpace.connectedComponent_eq_univ (k' (cylinderDiffeomorph M q).1) ▸ mem_univ _)
  have hseam : ∀ s, j₁ (l.bordism.targetCollar (Manifold.halfLineMk 0, s)) =
      j₂ (b.bordism.sourceCollar (Manifold.halfLineMk 0, s)) :=
    fun s => (hv.2.2.1.2 _ _).2 ⟨s, rfl, rfl⟩
  have hseam' : ∀ s, j₁' (a.bordism.targetCollar (Manifold.halfLineMk 0, s)) =
      j₂' (r.bordism.sourceCollar (Manifold.halfLineMk 0, s)) :=
    fun s => (hv'.2.2.1.2 _ _).2 ⟨s, rfl, rfl⟩
  refine (exists_diffeomorph_matching χ₀ hχ₀ cs ct ci co
    (W := l.bordism) (j := j₁) (j' := j₂' ∘ ψ) hv.1.1 (hv'.1.2.comp ψ.continuous) hv.2.1.1
    (hv'.2.1.2.comp ψ.injective)
    (fun w hw => hv.2.2.2.1 w (notMem_zero_of_interior (fun y => ?_) hw))
    (fun w hw => matched_comp ⟨ψ.isLocalDiffeomorph w, hψ w⟩ (hv'.2.2.2.2.1 _
      (notMem_zero_of_interior (fun y => ?_)
        (((ψ.isLocalDiffeomorph w).isInteriorPoint_iff (by simp)).1 hw))))
    (fun w hw => ?_) (fun w => ?_) (fun w => ?_)).elim fun χ ⟨hχ, ds, dt, di, dout, hmatch⟩ =>
      Transports.mk_eq_mk hdet hl (htr.trans hr) χ hχ hδ ds dt di dout hmatch
  · rw [l.bordism.boundary_eq]
    exact Or.inl (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
  · rw [r.bordism.boundary_eq]
    exact Or.inl (Or.inl ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
  · -- the boundary of `l` is matched by the given diffeomorphism
    rw [l.bordism.boundary_eq] at hw
    rw [z.bordism.boundary_eq]
    rcases hw with ((⟨⟨t, s⟩, ht, rfl⟩ | ⟨⟨t, s⟩, ht, rfl⟩) |
        (⟨⟨t, q⟩, ht, rfl⟩ | ⟨⟨t, q⟩, ht, rfl⟩)) <;>
      obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
    · refine ⟨_, Or.inl (Or.inl ⟨(Manifold.halfLineMk 0, s), ht, rfl⟩),
        vs _ (h0 he₁ s) ▸ mem_connectedComponent, ?_⟩
      rw [cs _ (h0 hδ s), ← vs' _ (h0 he₁' s), comp_apply, hsrc _ (h0 hε s), ← hseam']
      exact flip (mem_connectedComponent_map hv'.1.1 (ha.1 s))
    · refine ⟨_, Or.inl (Or.inr ⟨(Manifold.halfLineMk 0, β s), ht, rfl⟩), ?_, ?_⟩
      · rw [hseam, ← vt _ (h0 he₂ (β s))]
        exact mem_connectedComponent_map hv.1.2 (hb.1 s)
      · rw [ct _ (h0 hδ (β s)), ← vt' _ (h0 he₂' (β s)), comp_apply, htgt _ (h0 hε s)]
        exact mem_connectedComponent
    · refine ⟨_, Or.inr (Or.inl ⟨(Manifold.halfLineMk 0,
          Unoriented.BordismB.cylinderMap A.manifold.forget stackLeft q), ht, rfl⟩),
        hM₁ _ (h0 he₃ q) ▸ mem_connectedComponent, ?_⟩
      rw [comp_apply, hin _ (h0 hε q)]
      exact (congrArg₂ (fun v w => v ∈ connectedComponent w) (hM₂' _ (h0 he₃' q))
        (ci _ (h0 hδ _))).mpr (hside z'.bordism.forget.continuous_inCollar stackRight stackLeft q)
    · refine ⟨_, Or.inr (Or.inr ⟨(Manifold.halfLineMk 0,
          Unoriented.BordismB.cylinderMap B.manifold.forget stackLeft q), ht, rfl⟩),
        hN₁ _ (h0 he₃ q) ▸ mem_connectedComponent, ?_⟩
      rw [comp_apply, hout _ (h0 hε q)]
      exact (congrArg₂ (fun v w => v ∈ connectedComponent w) (hN₂' _ (h0 he₃' q))
        (co _ (h0 hδ _))).mpr (hside z'.bordism.forget.continuous_outCollar stackRight stackLeft q)
  · rcases hv.2.2.1.1.ge (mem_univ w) with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · exact ⟨u, mem_connectedComponent⟩
    · obtain ⟨s, hs⟩ := hb.2 v
      exact ⟨_, hseam s ▸ mem_connectedComponent_map hv.1.2 hs⟩
  · rcases hv'.2.2.1.1.ge (mem_univ w) with ⟨v, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨s, hs⟩ := ha.2 v
      obtain ⟨u, hu⟩ := ψ.surjective (r.bordism.sourceCollar (Manifold.halfLineMk 0, α s))
      refine ⟨u, ?_⟩
      rw [show (j₂' ∘ ψ) u = j₂' (r.bordism.sourceCollar (Manifold.halfLineMk 0, α s)) from
        congrArg j₂' hu, ← hseam']
      exact mem_connectedComponent_trans (mem_connectedComponent_map hv'.1.1 (flip (ha.1 s)))
        (mem_connectedComponent_map hv'.1.1 hs)
    · obtain ⟨q, rfl⟩ := ψ.surjective u
      exact ⟨q, mem_connectedComponent⟩

/-- **Naturality square over two isomorphisms of surfaces.**  When `a` and `b` are in the classes
of the mapping cylinders of `α` and `β`, the two stacks have one class. -/
theorem mk_eq_mk_of_transports_cylinders (hdet : WeightsDetermine A B)
    {ψ : l.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      r.bordism.carrier}
    (hψ : l.bordism.orientation.Preserves r.bordism.orientation ψ)
    {Φ : l.bounding.carrier → r.bounding.carrier} (htr : Transports l r ψ Φ)
    {α : CollarDiffeo f.bordism f'.bordism} {β : CollarDiffeo g.bordism g'.bordism}
    {ε : ℝ} (hε : 0 < ε)
    (hsrc : ∀ p : EuclideanHalfSpace 1 × f.bordism.carrier, p.1.1 0 < ε →
      ψ (l.bordism.sourceCollar p) = r.bordism.sourceCollar (p.1, α p.2))
    (htgt : ∀ p : EuclideanHalfSpace 1 × g.bordism.carrier, p.1.1 0 < ε →
      ψ (l.bordism.targetCollar p) = r.bordism.targetCollar (p.1, β p.2))
    (hin : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
      ψ (l.bordism.inCollar p) = r.bordism.inCollar p)
    (hout : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < ε →
      ψ (l.bordism.outCollar p) = r.bordism.outCollar p)
    (ha : Class.mk a.bordism = Class.ofDiffeo α) (hb : Class.mk b.bordism = Class.ofDiffeo β)
    (hz : IsStackedGluing l b z j₁ j₂ i₁ i₂) (hz' : IsStackedGluing a r z' j₁' j₂' i₁' i₂')
    (hl : Transports l z j₁ i₁) (hr : Transports r z' j₂' i₂') :
    TwoClass.mk z = TwoClass.mk z' := by
  refine mk_eq_mk_of_transports_square hdet hψ htr hε hsrc htgt hin hout
    (joinsEnds_of_mk_eq_ofDiffeo ha) (joinsEnds_of_mk_eq_ofDiffeo hb) hz hz' hl hr ?_
  rw [Class.IsVComp.eq_vcomp ⟨_, _, _, j₁, j₂, rfl, rfl, rfl, hz.1⟩,
    Class.IsVComp.eq_vcomp ⟨_, _, _, j₁', j₂', rfl, rfl, rfl, hz'.1⟩, ha, hb,
    ← Class.mk_relabelTarget, ← Class.mk_relabelSource]
  refine Class.mk_eq_mk_iff.2 ⟨ψ, hψ, ε, hε, hsrc, fun p hp => ?_, hin, hout⟩
  exact (htgt (p.1, β.toDiffeomorph.symm p.2) hp).trans
    (congrArg (fun x => r.bordism.targetCollar (p.1, x)) (β.toDiffeomorph.apply_symm_apply p.2))

section Associator

variable {A B C D : Obj} {f f' : Hom A B} {g g' : Hom B C} {e e' : Hom C D}
  {fg fg' : Hom A C} {ge ge' : Hom B D} {h h' q q' : Hom A D}
  {a₁ : f.bordism.carrier → fg.bordism.carrier} {a₂ : g.bordism.carrier → fg.bordism.carrier}
  {b₁ : f'.bordism.carrier → fg'.bordism.carrier}
  {b₂ : g'.bordism.carrier → fg'.bordism.carrier}
  {k₁ : f.bounding.carrier → fg.bounding.carrier} {k₂ : g.bounding.carrier → fg.bounding.carrier}
  {l₁ : f'.bounding.carrier → fg'.bounding.carrier}
  {l₂ : g'.bounding.carrier → fg'.bounding.carrier}
  {A₁ : fg.bordism.carrier → h.bordism.carrier} {A₂ : e.bordism.carrier → h.bordism.carrier}
  {B₁ : fg'.bordism.carrier → h'.bordism.carrier} {B₂ : e'.bordism.carrier → h'.bordism.carrier}
  {K₁ : fg.bounding.carrier → h.bounding.carrier} {K₂ : e.bounding.carrier → h.bounding.carrier}
  {L₁ : fg'.bounding.carrier → h'.bounding.carrier}
  {L₂ : e'.bounding.carrier → h'.bounding.carrier}
  {a₁' : g.bordism.carrier → ge.bordism.carrier} {a₂' : e.bordism.carrier → ge.bordism.carrier}
  {b₁' : g'.bordism.carrier → ge'.bordism.carrier}
  {b₂' : e'.bordism.carrier → ge'.bordism.carrier}
  {k₁' : g.bounding.carrier → ge.bounding.carrier} {k₂' : e.bounding.carrier → ge.bounding.carrier}
  {l₁' : g'.bounding.carrier → ge'.bounding.carrier}
  {l₂' : e'.bounding.carrier → ge'.bounding.carrier}
  {A₁' : f.bordism.carrier → q.bordism.carrier} {A₂' : ge.bordism.carrier → q.bordism.carrier}
  {B₁' : f'.bordism.carrier → q'.bordism.carrier} {B₂' : ge'.bordism.carrier → q'.bordism.carrier}
  {K₁' : f.bounding.carrier → q.bounding.carrier} {K₂' : ge.bounding.carrier → q.bounding.carrier}
  {L₁' : f'.bounding.carrier → q'.bounding.carrier}
  {L₂' : ge'.bounding.carrier → q'.bounding.carrier}
  {x : TwoHom f f'} {y : TwoHom g g'} {v : TwoHom e e'} {xy : TwoHom fg fg'} {l : TwoHom h h'}
  {yv : TwoHom ge ge'} {r : TwoHom q q'}
  {j₁ : x.bordism.carrier → xy.bordism.carrier} {j₂ : y.bordism.carrier → xy.bordism.carrier}
  {i₁ : x.bounding.carrier → xy.bounding.carrier} {i₂ : y.bounding.carrier → xy.bounding.carrier}
  {c₁ : xy.bordism.carrier → l.bordism.carrier} {c₂ : v.bordism.carrier → l.bordism.carrier}
  {d₁ : xy.bounding.carrier → l.bounding.carrier} {d₂ : v.bounding.carrier → l.bounding.carrier}
  {j₁' : y.bordism.carrier → yv.bordism.carrier} {j₂' : v.bordism.carrier → yv.bordism.carrier}
  {i₁' : y.bounding.carrier → yv.bounding.carrier} {i₂' : v.bounding.carrier → yv.bounding.carrier}
  {c₁' : x.bordism.carrier → r.bordism.carrier} {c₂' : yv.bordism.carrier → r.bordism.carrier}
  {d₁' : x.bounding.carrier → r.bounding.carrier} {d₂' : yv.bounding.carrier → r.bounding.carrier}
  {a : TwoHom h q} {b : TwoHom h' q'} {z z' : TwoHom h q'}
  {s₁ : l.bordism.carrier → z.bordism.carrier} {s₂ : b.bordism.carrier → z.bordism.carrier}
  {t₁ : l.bounding.carrier → z.bounding.carrier} {t₂ : b.bounding.carrier → z.bounding.carrier}
  {s₁' : a.bordism.carrier → z'.bordism.carrier} {s₂' : r.bordism.carrier → z'.bordism.carrier}
  {t₁' : a.bounding.carrier → z'.bounding.carrier}
  {t₂' : r.bounding.carrier → z'.bounding.carrier}

/-- **The associator is natural.**  Three representatives glued side by side, followed by a cell
over the regrouping of their targets, have the class of a cell over the regrouping of their
sources followed by the other grouping, as soon as stacking these cells keeps the weights. -/
theorem horizontal_assoc_natural (hdet : WeightsDetermine A D)
    (hxy : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y xy j₁ j₂ i₁ i₂)
    (hl : IsCollaredHGluing A₁ A₂ B₁ B₂ K₁ K₂ L₁ L₂ xy v l c₁ c₂ d₁ d₂)
    (hyv : IsCollaredHGluing a₁' a₂' b₁' b₂' k₁' k₂' l₁' l₂' y v yv j₁' j₂' i₁' i₂')
    (hr : IsCollaredHGluing A₁' A₂' B₁' B₂' K₁' K₂' L₁' L₂' x yv r c₁' c₂' d₁' d₂')
    {α : CollarDiffeo h.bordism q.bordism} (hα₁ : ∀ w, α (A₁ (a₁ w)) = A₁' w)
    (hα₂ : ∀ w, α (A₁ (a₂ w)) = A₂' (a₁' w)) (hα₃ : ∀ w, α (A₂ w) = A₂' (a₂' w))
    {β : CollarDiffeo h'.bordism q'.bordism} (hβ₁ : ∀ w, β (B₁ (b₁ w)) = B₁' w)
    (hβ₂ : ∀ w, β (B₁ (b₂ w)) = B₂' (b₁' w)) (hβ₃ : ∀ w, β (B₂ w) = B₂' (b₂' w))
    (ha : Class.mk a.bordism = Class.ofDiffeo α) (hb : Class.mk b.bordism = Class.ofDiffeo β)
    (hz : IsStackedGluing l b z s₁ s₂ t₁ t₂) (hz' : IsStackedGluing a r z' s₁' s₂' t₁' t₂')
    (hlz : Transports l z s₁ t₁) (hrz : Transports r z' s₂' t₂') :
    TwoClass.mk z = TwoClass.mk z' := by
  obtain ⟨ψ, Φ, ε, hψ, htr, -, -, -, hε, hin, hout, hsrc, htgt⟩ :=
    exists_transports_assoc hxy hl hyv hr
  exact mk_eq_mk_of_transports_cylinders hdet hψ htr hε (hsrc α hα₁ hα₂ hα₃)
    (htgt β hβ₁ hβ₂ hβ₃) hin hout ha hb hz hz' hlz hrz

end Associator

end BordismPresentation.Signature

end
