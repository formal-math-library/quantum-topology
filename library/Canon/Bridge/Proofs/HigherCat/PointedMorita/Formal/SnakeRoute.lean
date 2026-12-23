import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.FoldArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.FoldRoute
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairFold

/-!
# The two routes of a snake to the middle entries

In the ground chains of a Segal diagram let two objects over two entries and one vertical edge be
the folded short edges of a snake: at the middle vertex they are the two mergings of one object
over three entries.  Arrows of their entries to a degenerate edge and to two further edges, which
at the middle vertex are folds of arrows of pairs, give arrows from the folded edges and two
arrows at the middle ends of the further edges, from the folds of the pairs to two entries, so
that the two routes from the middle to the three entries agree.

## Main results

* `HigherCat.GammaFibred.exists_snakeRoute`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita Fam

section General

variable {P : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (hP : HasSegalEquivalences P)
  {k : ℕ} {a b : SimplexCategory}

/-- Restriction to a vertex undoes a degeneracy. -/
theorem map_degenerate (θ : ⦋0⦌ ⟶ ⦋1⦌) (ξ : ⦋1⦌ ⟶ ⦋0⦌)
    (z : P.obj ((k : SegalGamma), op ⦋0⦌)) :
    (P.map (hom₂ (𝟙 _) θ.op)).toFunctor.obj ((P.map (hom₂ (𝟙 _) ξ.op)).toFunctor.obj z) = z := by
  let i : @Quiver.Hom SegalGamma _ k k := 𝟙 _
  have e : hom₂ i ξ.op ≫ hom₂ i θ.op = 𝟙 _ := by
    refine Prod.ext (Category.comp_id _) ?_
    change ξ.op ≫ θ.op = 𝟙 _
    rw [← op_comp, Subsingleton.elim (θ ≫ ξ) (𝟙 _), op_id]
  exact congrArg (fun F : P.obj ((k : SegalGamma), op ⦋0⦌) ⟶ P.obj ((k : SegalGamma), op ⦋0⦌) =>
    F.toFunctor.obj z) ((P.map_comp _ _).symm.trans ((congrArg P.map e).trans (P.map_id _)))

/-- Completed by arrows of the middle entry, the routes through the blocks of one and two
entries and of two and one entries agree. -/
theorem Mor.comp_blockRoute_eq {n : ℕ} {T : P.obj (((3 : ℕ) : SegalGamma), op ⦋n⦌)}
    {z : P.obj (((1 : ℕ) : SegalGamma), op ⦋n⦌)} {Qc Qe : P.obj (((2 : ℕ) : SegalGamma), op ⦋n⦌)}
    (v : leftBlock (k := 1) (l := 2) T ⟶ z) (v' : rightBlock (k := 2) (l := 1) T ⟶ z)
    (wc : rightBlock (k := 1) (l := 2) T ⟶ Qc) (we : leftBlock (k := 2) (l := 1) T ⟶ Qe)
    [IsIso wc] [IsIso we] (d : Mor hP (op ⦋n⦌))
    (eBc : (Mor.tenM d (Mor.ofArrow hP v')).src = ofPoint (rightBlock (k := 1) (l := 2) T))
    (eBe : (Mor.tenM (Mor.ofArrow hP v) d).src = ofPoint (leftBlock (k := 2) (l := 1) T))
    (h : (Mor.blockRoute hP (k := 1) (l := 2) v wc).tgt = (Mor.tenM (Mor.foldIso hP z)
      (Mor.comp (Mor.foldIso hP Qc)
        (Mor.comp (Mor.ofArrow hP (inv wc)) (Mor.tenM d (Mor.ofArrow hP v')) eBc.symm) rfl)).src)
    (h' : (Mor.blockRoute hP (k := 2) (l := 1) we v').tgt = (Mor.tenM
      (Mor.comp (Mor.foldIso hP Qe)
        (Mor.comp (Mor.ofArrow hP (inv we)) (Mor.tenM (Mor.ofArrow hP v) d) eBe.symm) rfl)
      (Mor.foldIso hP z)).src) :
    Mor.comp (Mor.blockRoute hP (k := 1) (l := 2) v wc) _ h =
      Mor.comp (Mor.blockRoute hP (k := 2) (l := 1) we v') _ h' :=
  (Mor.comp_foldIso_blocks_right hP (k := 1) (l := 2) v wc _ eBc eBc.symm rfl h
    ((ofPoint_append (k := 1) (l := 2) T).trans (congrArg (Fam.append _) eBc.symm))).trans
    (((squareData hP).comp_congr (n := n) (f := Mor.foldIso hP T) rfl
      ((squareData hP).tenM_assoc (n := n) (Mor.ofArrow hP v) d (Mor.ofArrow hP v')).symm
      ((ofPoint_append (k := 1) (l := 2) T).trans (congrArg (Fam.append _) eBc.symm))).trans
      (Mor.comp_foldIso_blocks_left hP (k := 2) (l := 1) we v' _ eBe eBe.symm rfl h'
        ((ofPoint_append (k := 2) (l := 1) T).trans
          (congrArg (Fam.append · _) eBe.symm))).symm)

end General

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} (hA : IsSegalDiagram A)

/-- Every arrow of the ground is invertible. -/
theorem isIso_hoFunctor_ground {c : SegalGamma × SimplexCategoryᵒᵖ} {p q : (hoFunctor
    (isSegalDiagram_ground hA)).obj c}
    (v : p ⟶ q) : IsIso v :=
  HoPoint.IsPath.isIso (isPath_hoFunctor_ground hA v)

/-- At one entry the fold of an arrow has the arrow of the arrow. -/
theorem arrow_fold_one {n : SimplexCategoryᵒᵖ}
    {p q : (hoFunctor (isSegalDiagram_ground hA)).obj (((1 : ℕ) : SegalGamma), n)} (v : p ⟶ q) :
    HoPoint.arrow (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (SegalGamma.foldMorphism 1) (𝟙
        n))).toFunctor.map v) =
      HoPoint.arrow v := by
  refine (arrow_hoFunctor_map _ _ v).trans ?_
  have e : SegalGamma.foldMorphism 1 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :=
    SegalGamma.hom_ext (by decide)
  simp [e, HoPoint.map_id_arrow_eq]

/-- A route followed by arrows of two entries differs from any route of this form by a product
of loops. -/
theorem exists_eq_comp_tenM {Q : (hoFunctor (isSegalDiagram_ground hA)).obj (((2 : ℕ) :
    SegalGamma), op ⦋0⦌)}
    {X₀ X₁ c d p : Mor (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (op ⦋0⦌)}
    (h : (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) Q).tgt =
        (Mor.tenM X₀ X₁).src)
    (hp : p = Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) Q)
        (Mor.tenM X₀ X₁) h)
    (h' : (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) Q).tgt =
        (Mor.tenM c d).src)
    (hc : c.src = X₀.src) (hd : d.src = X₁.src) :
    ∃ (a b : Mor (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (op ⦋0⦌)) (g : p.tgt =
        (Mor.tenM a b).src),
      a.src = X₀.tgt ∧ a.tgt = c.tgt ∧ b.src = X₁.tgt ∧ b.tgt = d.tgt ∧
        Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) Q)
            (Mor.tenM c d) h' = Mor.comp p (Mor.tenM a b) g := by
  obtain ⟨i, hi, hi', ei, -⟩ := isIso_chains_ground hA (n := 0) X₀
  obtain ⟨j, hj, hj', ej, -⟩ := isIso_chains_ground hA (n := 0) X₁
  have ha : i.tgt = c.src := hi'.trans hc.symm
  have hb : j.tgt = d.src := hj'.trans hd.symm
  subst hp
  refine ⟨Mor.comp i c ha, Mor.comp j d hb, congrArg₂ Fam.append hi hj, hi.symm, rfl, hj.symm,
    rfl, ?_⟩
  refine Eq.trans ?_ (Mor.comp_assoc (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
      (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) Q) (Mor.tenM X₀ X₁)
    (Mor.tenM (Mor.comp i c ha) (Mor.comp j d hb)) h (congrArg₂ Fam.append hi hj)).symm
  refine Mor.comp_congr _ rfl ?_ h' _
  refine Eq.trans ?_ (Mor.tenM_comp X₀ (Mor.comp i c ha) X₁ (Mor.comp j d hb) hi hj)
  refine congrArg₂ Mor.tenM ?_ ?_
  · refine Eq.trans ?_ (Mor.comp_assoc _ X₀ i c hi ha)
    exact (Mor.comp_one_left _ c X₀.src hc.symm).symm.trans
      (Mor.comp_congr _ ei.symm rfl hc.symm ha)
  · refine Eq.trans ?_ (Mor.comp_assoc _ X₁ j d hj hb)
    exact (Mor.comp_one_left _ d X₁.src hd.symm).symm.trans
      (Mor.comp_congr _ ej.symm rfl hd.symm hb)

/-- **The two routes of a snake agree at the middle.** -/
theorem exists_snakeRoute {T : (hoFunctor (isSegalDiagram_ground hA)).obj (((3 : ℕ) : SegalGamma),
    op ⦋0⦌)}
    {P₁ P₂ : (hoFunctor (isSegalDiagram_ground hA)).obj (((2 : ℕ) : SegalGamma), op ⦋1⦌)}
    {z w : (hoFunctor (isSegalDiagram_ground hA)).obj (((1 : ℕ) : SegalGamma), op ⦋0⦌)}
    {Ec Ee : (hoFunctor (isSegalDiagram_ground hA)).obj (((1 : ℕ) : SegalGamma), op ⦋1⦌)}
    {Qc Qe : (hoFunctor (isSegalDiagram_ground hA)).obj (((2 : ℕ) : SegalGamma), op ⦋0⦌)}
    (h₁ : ((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx ![1]).op)).toFunctor.obj P₁
        = merged (k := 1) (l := 2) T)
    (h₂ : ((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx ![0]).op)).toFunctor.obj P₂
        = merged (k := 2) (l := 1) T)
    (A₀ : entry P₁ 0 ⟶
      ((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋0⦌
          0).op)).toFunctor.obj z)
    (A₁ : entry P₂ 1 ⟶
      ((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋0⦌
          0).op)).toFunctor.obj z)
    (B₁ : entry P₁ 1 ⟶ Ec) (B₂ : entry P₂ 0 ⟶ Ee) (D : entry T 1 ⟶ w)
    (wc : rightBlock (k := 1) (l := 2) T ⟶ Qc) (we : leftBlock (k := 2) (l := 1) T ⟶ Qe)
    (hc : HoPoint.arrow (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx
        ![1]).op)).toFunctor.map B₁) =
      HoPoint.arrow (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (SegalGamma.foldMorphism 2)
          (𝟙 _))).toFunctor.map wc))
    (he : HoPoint.arrow (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx
        ![0]).op)).toFunctor.map B₂) =
      HoPoint.arrow (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (SegalGamma.foldMorphism 2)
          (𝟙 _))).toFunctor.map we)) :
    ∃ (M₁ M₂ : Mor (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (op ⦋1⦌)) (p q : Mor
        (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (op ⦋0⦌)),
      M₁.src = ofPoint (fold P₁) ∧
      M₁.tgt = (ofPoint (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _)
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)).toFunctor.obj z)).append (ofPoint Ec) ∧
      M₂.src = ofPoint (fold P₂) ∧
      M₂.tgt = (ofPoint Ee).append (ofPoint (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _)
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)).toFunctor.obj z)) ∧
      p.src = ofPoint (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx
          ![0]).op)).toFunctor.obj Ee) ∧
      p.tgt = (ofPoint z).append (ofPoint w) ∧
      q.src = ofPoint (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx
          ![1]).op)).toFunctor.obj Ec) ∧
      q.tgt = (ofPoint w).append (ofPoint z) ∧
      (∀ h h', Mor.comp (Mor.resM (vtx ![1]).op M₁) (Mor.tenM (Mor.one (ofPoint z)) q) h =
        Mor.comp (Mor.resM (vtx ![0]).op M₂) (Mor.tenM p (Mor.one (ofPoint z))) h') ∧
      (∀ (c d : Mor (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (op ⦋0⦌)) (h :
          (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) Qe).tgt =
          (Mor.tenM c d).src),
        c.src = ofPoint (entry Qe 0) → d.src = ofPoint (entry Qe 1) →
        ∃ (a b : Mor (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (op ⦋0⦌)) (g :
            p.tgt = (Mor.tenM a b).src),
          a.src = ofPoint z ∧ a.tgt = c.tgt ∧ b.src = ofPoint w ∧ b.tgt = d.tgt ∧
            Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) Qe)
                (Mor.tenM c d) h = Mor.comp p (Mor.tenM a b) g) ∧
      (∀ (c d : Mor (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (op ⦋0⦌)) (h :
          (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) Qc).tgt =
          (Mor.tenM c d).src),
        c.src = ofPoint (entry Qc 0) → d.src = ofPoint (entry Qc 1) →
        ∃ (a b : Mor (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (op ⦋0⦌)) (g :
            q.tgt = (Mor.tenM a b).src),
          a.src = ofPoint w ∧ a.tgt = c.tgt ∧ b.src = ofPoint z ∧ b.tgt = d.tgt ∧
            Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) Qc)
                (Mor.tenM c d) h = Mor.comp q (Mor.tenM a b) g) := by
  have := isIso_hoFunctor_ground hA wc
  have := isIso_hoFunctor_ground hA we
  -- the straight arrows at the middle
  have hl : leftBlock (k := 1) (l := 2) T =
      ((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx ![1]).op)).toFunctor.obj (entry
          P₁ 0) :=
    ((fold_one _).symm.trans (entry_merged_zero (k := 1) (l := 2) T).symm).trans
      ((congrArg (entry · 0) h₁.symm).trans (entry_res _ P₁ 0).symm)
  have hr : rightBlock (k := 2) (l := 1) T =
      ((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx ![0]).op)).toFunctor.obj (entry
          P₂ 1) :=
    ((fold_one _).symm.trans (entry_merged_one (k := 2) (l := 1) T).symm).trans
      ((congrArg (entry · 1) h₂.symm).trans (entry_res _ P₂ 1).symm)
  let v : leftBlock (k := 1) (l := 2) T ⟶ z :=
    eqToHom hl ≫ ((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx
        ![1]).op)).toFunctor.map A₀ ≫
      eqToHom (map_degenerate (vtx ![1]) _ z)
  let v' : rightBlock (k := 2) (l := 1) T ⟶ z :=
    eqToHom hr ≫ ((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx
        ![0]).op)).toFunctor.map A₁ ≫
      eqToHom (map_degenerate (vtx ![0]) _ z)
  have := isIso_hoFunctor_ground hA v
  have := isIso_hoFunctor_ground hA v'
  have ev : Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (((hoFunctor
      (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx ![1]).op)).toFunctor.map A₀) =
      Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (((hoFunctor
          (isSegalDiagram_ground hA)).map (hom₂ (SegalGamma.foldMorphism 1) (𝟙 _))).toFunctor.map
          v) :=
    ofArrow_congr_arrow _ _ _ _
      ((arrow_fold_one hA v).trans (HoPoint.arrow_congr _ _ _)).symm
  have ev' : Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (((hoFunctor
      (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx ![0]).op)).toFunctor.map A₁) =
      Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (((hoFunctor
          (isSegalDiagram_ground hA)).map (hom₂ (SegalGamma.foldMorphism 1) (𝟙 _))).toFunctor.map
          v') :=
    ofArrow_congr_arrow _ _ _ _
      ((arrow_fold_one hA v').trans (HoPoint.arrow_congr _ _ _)).symm
  have ec : Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (((hoFunctor
      (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx ![1]).op)).toFunctor.map B₁) =
      Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (((hoFunctor
          (isSegalDiagram_ground hA)).map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map
          wc) :=
    ofArrow_congr_arrow _ _ _ _ hc
  have ee : Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (((hoFunctor
      (isSegalDiagram_ground hA)).map (hom₂ (𝟙 _) (vtx ![0]).op)).toFunctor.map B₂) =
      Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (((hoFunctor
          (isSegalDiagram_ground hA)).map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map
          we) :=
    ofArrow_congr_arrow _ _ _ _ he
  -- the arrows of the pairs of entries beside the straight ones
  let Bc := Mor.tenM (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) D)
      (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) v')
  let Be := Mor.tenM (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) v)
      (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) D)
  have hm : entry (rightBlock (k := 1) (l := 2) T) 0 = entry T 1 :=
    map_obj_comp (SegalGamma.collapseRight_comp_segal 1 2 0) T
  have hm' : entry (leftBlock (k := 2) (l := 1) T) 1 = entry T 1 :=
    map_obj_comp (SegalGamma.collapseLeft_comp_segal 2 1 1) T
  have hb : entry (rightBlock (k := 1) (l := 2) T) 1 = rightBlock (k := 2) (l := 1) T :=
    (map_obj_comp (SegalGamma.collapseRight_comp_segal 1 2 1) T).trans
      ((map_obj_comp (SegalGamma.collapseRight_comp_segal 2 1 0) T).symm.trans (segal_one _))
  have ha : entry (leftBlock (k := 2) (l := 1) T) 0 = leftBlock (k := 1) (l := 2) T :=
    (map_obj_comp (SegalGamma.collapseLeft_comp_segal 2 1 0) T).trans
      ((map_obj_comp (SegalGamma.collapseLeft_comp_segal 1 2 0) T).symm.trans (segal_one _))
  have eBc : Bc.src = ofPoint (rightBlock (k := 1) (l := 2) T) :=
    (congrArg₂ (fun s t => (ofPoint s).append (ofPoint t)) hm.symm hb.symm).trans
      (ofPoint_two _).symm
  have eBe : Be.src = ofPoint (leftBlock (k := 2) (l := 1) T) :=
    (congrArg₂ (fun s t => (ofPoint s).append (ofPoint t)) ha.symm hm'.symm).trans
      (ofPoint_two _).symm
  -- the arrows from the folded edges, and those at the corners
  have g₁ : (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) P₁).tgt =
      (Mor.tenM (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) A₀)
          (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) B₁)).src :=
          ofPoint_two P₁
  have g₂ : (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) P₂).tgt =
      (Mor.tenM (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) B₂)
          (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) A₁)).src :=
          ofPoint_two P₂
  let M₁ := Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) P₁) _
      g₁
  let M₂ := Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) P₂) _
      g₂
  let X := Mor.comp (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (inv
      wc)) Bc eBc.symm
  let Y := Mor.comp (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (inv
      we)) Be eBe.symm
  let q := Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) Qc) X
      rfl
  let p := Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) Qe) Y
      rfl
  -- the two routes
  have r₁ : Mor.resM (vtx ![1]).op M₁ = Mor.blockRoute (hasSegalEquivalences_hoFunctor
      (isSegalDiagram_ground hA)) (k := 1) (l := 2) v wc := by
    refine (Mor.resM_comp _ _ _ g₁).trans (Mor.comp_congr _ ?_ ?_ _ _)
    · exact (Mor.resM_foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) _
        P₁).trans (congrArg (fun t => Mor.foldIso (hasSegalEquivalences_hoFunctor
        (isSegalDiagram_ground hA)) t) h₁)
    · exact ((squareData (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))).resM_tenM _
        (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) A₀) (Mor.ofArrow
        (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) B₁)).trans
        (congrArg₂ Mor.tenM ((Mor.resM_ofArrow (hasSegalEquivalences_hoFunctor
            (isSegalDiagram_ground hA)) _ _).trans ev)
          ((Mor.resM_ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) _ _).trans
              ec))
  have r₂ : Mor.resM (vtx ![0]).op M₂ = Mor.blockRoute (hasSegalEquivalences_hoFunctor
      (isSegalDiagram_ground hA)) (k := 2) (l := 1) we v' := by
    refine (Mor.resM_comp _ _ _ g₂).trans (Mor.comp_congr _ ?_ ?_ _ _)
    · exact (Mor.resM_foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) _
        P₂).trans (congrArg (fun t => Mor.foldIso (hasSegalEquivalences_hoFunctor
        (isSegalDiagram_ground hA)) t) h₂)
    · exact ((squareData (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))).resM_tenM _
        (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) B₂) (Mor.ofArrow
        (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) A₁)).trans
        (congrArg₂ Mor.tenM ((Mor.resM_ofArrow (hasSegalEquivalences_hoFunctor
            (isSegalDiagram_ground hA)) _ _).trans ee)
          ((Mor.resM_ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) _ _).trans
              ev'))
  refine ⟨M₁, M₂, p, q, rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, fun h h' => ?_,
    fun c d h hc₀ hd₀ => ?_, fun c d h hc₀ hd₀ => ?_⟩
  · exact congrArg ofPoint (HoPoint.eq_of_arrow_eq_right he).symm
  · exact congrArg ofPoint (HoPoint.eq_of_arrow_eq_right hc).symm
  · have hr₁ : (Mor.blockRoute (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (k := 1)
      (l := 2) v wc).tgt =
        (Mor.tenM (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) z)
            q).src :=
      (congrArg Mor.tgt r₁).symm.trans
        (h.trans (congrArg (fun t => (Mor.tenM t q).src) (Mor.foldIso_one
            (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) z).symm))
    have hr₂ : (Mor.blockRoute (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (k := 2)
        (l := 1) we v').tgt =
        (Mor.tenM p (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
            z)).src :=
      (congrArg Mor.tgt r₂).symm.trans
        (h'.trans (congrArg (fun t => (Mor.tenM p t).src) (Mor.foldIso_one
            (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) z).symm))
    exact ((Mor.comp_congr _ r₁
      (congrArg (Mor.tenM · q) (Mor.foldIso_one (hasSegalEquivalences_hoFunctor
          (isSegalDiagram_ground hA)) z).symm) h hr₁).trans
      (Mor.comp_blockRoute_eq (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) v v' wc
          we (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) D) eBc eBe
          hr₁ hr₂)).trans
      (Mor.comp_congr _ r₂ (congrArg (Mor.tenM p) (Mor.foldIso_one (hasSegalEquivalences_hoFunctor
          (isSegalDiagram_ground hA)) z).symm) h' hr₂).symm
  · let f₀ := Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
      (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙
          _))).toFunctor.map (inv we))
    let f₁ := Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
      (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙
          _))).toFunctor.map (inv we))
    refine exists_eq_comp_tenM hA (Q := Qe)
      (X₀ := Mor.comp f₀ (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
          v) (congrArg ofPoint ha))
      (X₁ := Mor.comp f₁ (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
          D) (congrArg ofPoint hm')) (ofPoint_two Qe) ?_ h hc₀ hd₀
    exact Mor.comp_congr _ rfl ((Mor.comp_congr _ (Mor.ofArrow_two (hasSegalEquivalences_hoFunctor
        (isSegalDiagram_ground hA)) (inv we)) rfl _ _).trans
      (Mor.tenM_comp f₀ (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) v)
          f₁ (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) D) (congrArg
          ofPoint ha)
        (congrArg ofPoint hm')).symm) _ _
  · let f₀ := Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
      (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙
          _))).toFunctor.map (inv wc))
    let f₁ := Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
      (((hoFunctor (isSegalDiagram_ground hA)).map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙
          _))).toFunctor.map (inv wc))
    refine exists_eq_comp_tenM hA (Q := Qc)
      (X₀ := Mor.comp f₀ (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
          D) (congrArg ofPoint hm))
      (X₁ := Mor.comp f₁ (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA))
          v') (congrArg ofPoint hb)) (ofPoint_two Qc) ?_ h hc₀ hd₀
    exact Mor.comp_congr _ rfl ((Mor.comp_congr _ (Mor.ofArrow_two (hasSegalEquivalences_hoFunctor
        (isSegalDiagram_ground hA)) (inv wc)) rfl _ _).trans
      (Mor.tenM_comp f₀ (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) D)
          f₁ (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) v') (congrArg
          ofPoint hm)
        (congrArg ofPoint hb)).symm) _ _

end HigherCat.GammaFibred
