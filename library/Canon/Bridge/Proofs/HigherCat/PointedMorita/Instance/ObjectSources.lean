import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.Binding
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.ObjectNormal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakePerfect
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.DataMap

/-!
# Duals of an object from binding squares and snakes

Let `U` be a map keeping paths from a calculus `C₀`, in which paths are kept exactly, to a
calculus `C` of cells.  At an object of `C₀` the planar and the binding constructions give, in
`C`, vertical pairings with invertible snakes and binding squares, and, in `C₀`, paths joining
the ends of the binding edges to those of the pairings and a horizontal snake whose edges are
joined by paths to these edges, the middle ends agreeing up to a product of paths, with long edge
joined to the identity.  These give a dual of the image of the object, with the same partner and
evaluation, whose companions and unit composite come from `C₀`.

## Main definitions and results

* `HigherCat.PointedMorita.ObjectSources`
* `HigherCat.PointedMorita.ObjectSources.exists_objectDuals`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

open SquareData

/-- A pairing and binding squares, with paths joining them and a horizontal snake. -/
structure ObjectSources {C₀ C : SquareCalculus.{u}} (U : C₀.toSquareData.Hom C.toSquareData)
    (P₀ : PathClass C₀) (B : C₀.Ob 0) : Type u where
  /-- The partner. -/
  σB : C₀.Ob 0
  /-- The evaluation. -/
  e : C.Mor 0
  /-- The coevaluation. -/
  c : C.Mor 0
  src_e : C.src e = C.ten (U.ob B) (U.ob σB)
  tgt_e : C.tgt e = C.unit 0
  src_c : C.src c = C.unit 0
  tgt_c : C.tgt c = C.ten (U.ob σB) (U.ob B)
  snake : ∀ h, C.IsIso (C.comp (C.tenM (C.one (U.ob B)) c) (C.tenM e (C.one (U.ob B))) h)
  snake' : ∀ h,
    C.IsIso (C.comp (C.tenM c (C.one (U.ob σB))) (C.tenM (C.one (U.ob σB)) e) h)
  /-- The edge of the evaluation. -/
  Ef : C₀.Ob 1
  /-- The edge of the coevaluation. -/
  Eg : C₀.Ob 1
  /-- The corner of the evaluation, up to paths `B ⊗ σB`. -/
  p : C₀.Mor 0
  /-- The far end of the evaluation, up to paths the unit. -/
  o : C₀.Mor 0
  /-- The near end of the coevaluation, up to paths the unit. -/
  o' : C₀.Mor 0
  /-- The corner of the coevaluation, up to paths `σB ⊗ B`. -/
  q : C₀.Mor 0
  isPath_p : P₀.IsPath p
  isPath_o : P₀.IsPath o
  isPath_o' : P₀.IsPath o'
  isPath_q : P₀.IsPath q
  src_p : C₀.src p = C₀.res (vtx ![0]) Ef
  src_o : C₀.src o = C₀.res (vtx ![1]) Ef
  src_o' : C₀.src o' = C₀.res (vtx ![0]) Eg
  src_q : C₀.src q = C₀.res (vtx ![1]) Eg
  tgt_p : C₀.tgt p = C₀.ten B σB
  tgt_o : C₀.tgt o = C₀.unit 0
  tgt_o' : C₀.tgt o' = C₀.unit 0
  tgt_q : C₀.tgt q = C₀.ten σB B
  /-- The binding square of the evaluation. -/
  f : C.Mor 1
  /-- The reversed binding square of the evaluation. -/
  f' : C.Mor 1
  /-- The binding square of the coevaluation. -/
  g : C.Mor 1
  /-- The reversed binding square of the coevaluation. -/
  g' : C.Mor 1
  src_f : C.src f = U.ob Ef
  tgt_f : C.tgt f = C.deg 1 (U.ob (C₀.src o))
  f₁ : C.resM (vtx ![1]) f = C.one (U.ob (C₀.src o))
  src_f' : C.src f' = C.deg 1 (U.ob (C₀.src p))
  tgt_f' : C.tgt f' = C.src f
  f'₀ : C.resM (vtx ![0]) f' = C.one (U.ob (C₀.src p))
  f'₁ : C.resM (vtx ![1]) f' = C.resM (vtx ![0]) f
  paste_f : ∀ h, C.comp f' f h = C.degM 1 (C.resM (vtx ![0]) f)
  link_e : ∀ h h', C.comp (U.mor p) e h = C.comp (C.resM (vtx ![0]) f) (U.mor o) h'
  src_g : C.src g = U.ob Eg
  tgt_g : C.tgt g = C.deg 1 (U.ob (C₀.src q))
  g₁ : C.resM (vtx ![1]) g = C.one (U.ob (C₀.src q))
  src_g' : C.src g' = C.deg 1 (U.ob (C₀.src o'))
  tgt_g' : C.tgt g' = C.src g
  g'₀ : C.resM (vtx ![0]) g' = C.one (U.ob (C₀.src o'))
  g'₁ : C.resM (vtx ![1]) g' = C.resM (vtx ![0]) g
  paste_g : ∀ h, C.comp g' g h = C.degM 1 (C.resM (vtx ![0]) g)
  link_c : ∀ h h', C.comp (U.mor o') c h = C.comp (C.resM (vtx ![0]) g) (U.mor q) h'
  /-- The horizontal snake. -/
  K : C₀.Ob 2
  /-- The horizontal edge over the evaluation. -/
  eX : C₀.Mor 1
  /-- The horizontal edge over the coevaluation. -/
  cX : C₀.Mor 1
  /-- The first edge of the snake. -/
  k₁ : C₀.Mor 1
  /-- The second edge of the snake. -/
  k₂ : C₀.Mor 1
  /-- The long edge of the snake. -/
  k₃ : C₀.Mor 1
  isPath_eX : P₀.IsPath eX
  isPath_cX : P₀.IsPath cX
  isPath_k₁ : P₀.IsPath k₁
  isPath_k₂ : P₀.IsPath k₂
  isPath_k₃ : P₀.IsPath k₃
  tgt_eX : C₀.tgt eX = Ef
  tgt_cX : C₀.tgt cX = Eg
  src_eX₀ : C₀.res (vtx ![0]) (C₀.src eX) = C₀.ten B σB
  src_cX₁ : C₀.res (vtx ![1]) (C₀.src cX) = C₀.ten σB B
  /-- The corner of the evaluation differs from that of the snake by a product of paths. -/
  eX₀ : ∃ a b : C₀.Mor 0, P₀.IsPath a ∧ P₀.IsPath b ∧ C₀.src a = B ∧ C₀.tgt a = B ∧
    C₀.src b = σB ∧ C₀.tgt b = σB ∧ ∀ h, C₀.comp (C₀.resM (vtx ![0]) eX) p h = C₀.tenM a b
  /-- The corner of the coevaluation differs from that of the snake by a product of paths. -/
  cX₁ : ∃ a b : C₀.Mor 0, P₀.IsPath a ∧ P₀.IsPath b ∧ C₀.src a = σB ∧ C₀.tgt a = σB ∧
    C₀.src b = B ∧ C₀.tgt b = B ∧ ∀ h, C₀.comp (C₀.resM (vtx ![1]) cX) q h = C₀.tenM a b
  src_k₁ : C₀.src k₁ = C₀.res (vtx ![0, 1]) K
  tgt_k₁ : C₀.tgt k₁ = C₀.ten (C₀.deg 1 B) (C₀.src cX)
  src_k₂ : C₀.src k₂ = C₀.res (vtx ![1, 2]) K
  tgt_k₂ : C₀.tgt k₂ = C₀.ten (C₀.src eX) (C₀.deg 1 B)
  middle : C₀.resM (vtx ![1]) k₁ = C₀.resM (vtx ![0]) k₂
  src_k₃ : C₀.src k₃ = C₀.res (vtx ![0, 2]) K
  tgt_k₃ : C₀.tgt k₃ = C₀.deg 1 B

namespace ObjectSources

variable {C₀ C : SquareCalculus.{u}} {U : C₀.toSquareData.Hom C.toSquareData} {P₀ : PathClass C₀}
  {B : C₀.Ob 0} (L : ObjectSources U P₀ B) {P : PathClass C}

/-- The dual of the image of the object, with companions from `C₀`. -/
theorem exists_objectDuals (hU : ∀ {n : ℕ} {f : C₀.Mor n}, P₀.IsPath f → P.IsPath (U.mor f)) :
    ∃ (D : ObjectDuals P (U.ob B)) (e₁ c₁ : C₀.Ob 1), D.σB = U.ob L.σB ∧ D.e = L.e ∧
      D.e₁ = U.ob e₁ ∧ D.c₁ = U.ob c₁ ∧ C₀.res (vtx ![0]) e₁ = C₀.ten B L.σB ∧
      C₀.res (vtx ![1]) e₁ = C₀.unit 0 ∧ C₀.res (vtx ![0]) c₁ = C₀.unit 0 ∧
      C₀.res (vtx ![1]) c₁ = C₀.ten L.σB B ∧
      P₀.HasUnitPath B (C₀.ten (C₀.deg 1 B) c₁) (C₀.ten e₁ (C₀.deg 1 B)) := by
  obtain ⟨a, b, ha, hb, as, at', bs, bt, hab⟩ := L.eX₀
  obtain ⟨u, v, hu, hv, us, ut, vs, vt, huv⟩ := L.cX₁
  -- moving the ends of the companions
  obtain ⟨kE, hkE, kEs, kE₀, kE₁⟩ :=
    P₀.exists_reframe L.Ef L.p L.o L.isPath_p L.isPath_o L.src_p L.src_o
  obtain ⟨kC, hkC, kCs, kC₀, kC₁⟩ :=
    P₀.exists_reframe L.Eg L.o' L.q L.isPath_o' L.isPath_q L.src_o' L.src_q
  have he₀ : C₀.res (vtx ![0]) (C₀.tgt kE) = C₀.ten B L.σB := by rw [← C₀.tgt_resM, kE₀, L.tgt_p]
  have he₁ : C₀.res (vtx ![1]) (C₀.tgt kE) = C₀.unit 0 := by rw [← C₀.tgt_resM, kE₁, L.tgt_o]
  have hc₀ : C₀.res (vtx ![0]) (C₀.tgt kC) = C₀.unit 0 := by rw [← C₀.tgt_resM, kC₀, L.tgt_o']
  have hc₁ : C₀.res (vtx ![1]) (C₀.tgt kC) = C₀.ten L.σB B := by rw [← C₀.tgt_resM, kC₁, L.tgt_q]
  -- the snake over the moved companions
  have he : C₀.tgt L.eX = C₀.src kE := L.tgt_eX.trans kEs.symm
  have hc : C₀.tgt L.cX = C₀.src kC := L.tgt_cX.trans kCs.symm
  have h₁ : C₀.tgt L.k₁ = C₀.src (C₀.tenM (C₀.one (C₀.deg 1 B)) (C₀.comp L.cX kC hc)) := by
    rw [L.tgt_k₁, C₀.src_tenM, C₀.src_one, C₀.src_comp]
  have h₂ : C₀.tgt L.k₂ = C₀.src (C₀.tenM (C₀.comp L.eX kE he) (C₀.one (C₀.deg 1 B))) := by
    rw [L.tgt_k₂, C₀.src_tenM, C₀.src_one, C₀.src_comp]
  obtain ⟨a', aa, a't, ha', ea, -⟩ := P₀.exists_symm ha
  obtain ⟨b', bb, b't, hb', eb, -⟩ := P₀.exists_symm hb
  rw [at'] at aa; rw [bt] at bb
  rw [as] at a't ea; rw [bs] at b't eb
  have hbu : C₀.tgt b' = C₀.src u := b't.trans us.symm
  obtain ⟨r, r₁', r₂', hr, hr₁, hr₂, rs, r₁s, r₁t, r₂s, r₂t, r₀, r₁, hK⟩ :=
    P₀.exists_hasUnitPath hc₀ hc₁ he₀ he₁ (K := L.K)
      (P₀.isPath_comp h₁ L.isPath_k₁ (P₀.isPath_tenM (P₀.isPath_one _)
        (P₀.isPath_comp hc L.isPath_cX hkC)))
      (P₀.isPath_comp h₂ L.isPath_k₂ (P₀.isPath_tenM (P₀.isPath_comp he L.isPath_eX hkE)
        (P₀.isPath_one _))) L.isPath_k₃
      (by rw [C₀.src_comp, L.src_k₁]) (by rw [C₀.tgt_comp, C₀.tgt_tenM, C₀.tgt_one, C₀.tgt_comp])
      (by rw [C₀.src_comp, L.src_k₂]) (by rw [C₀.tgt_comp, C₀.tgt_tenM, C₀.tgt_one, C₀.tgt_comp])
      L.src_k₃ L.tgt_k₃ ha' (P₀.isPath_comp hbu hb' hu) hv aa.symm
      ((C₀.src_comp _ _ _).trans bb.symm) vs a't ((C₀.tgt_comp _ _ _).trans ut) vt (fun h => by
        obtain ⟨g₁, eg₁⟩ := resM_comp_eq (vtx ![1]) h₁ rfl
          (by rw [C₀.resM_tenM, C₀.resM_one, C₀.res_deg, C₀.deg_zero] :
            C₀.resM (vtx ![1]) (C₀.tenM (C₀.one (C₀.deg 1 B)) (C₀.comp L.cX kC hc)) =
              C₀.tenM (C₀.one B) (C₀.resM (vtx ![1]) (C₀.comp L.cX kC hc)))
        obtain ⟨g₂, eg₂⟩ := resM_comp_eq (vtx ![0]) h₂ rfl
          (by rw [C₀.resM_tenM, C₀.resM_one, C₀.res_deg, C₀.deg_zero] :
            C₀.resM (vtx ![0]) (C₀.tenM (C₀.comp L.eX kE he) (C₀.one (C₀.deg 1 B))) =
              C₀.tenM (C₀.resM (vtx ![0]) (C₀.comp L.eX kE he)) (C₀.one B))
        have hcx : C₀.resM (vtx ![1]) (C₀.comp L.cX kC hc) = C₀.tenM u v := by
          obtain ⟨g, eg⟩ := resM_comp_eq (vtx ![1]) hc rfl kC₁
          exact eg.trans (huv _)
        have hex : C₀.resM (vtx ![0]) (C₀.comp L.eX kE he) = C₀.tenM a b := by
          obtain ⟨g, eg⟩ := resM_comp_eq (vtx ![0]) he rfl kE₀
          exact eg.trans (hab _)
        have hm : C₀.tgt (C₀.tenM (C₀.tenM a b) (C₀.one B)) =
            C₀.src (C₀.tenM a' (C₀.tenM (C₀.comp b' u hbu) v)) := by
          simp only [C₀.tgt_tenM, C₀.src_tenM, C₀.tgt_one, C₀.src_comp, at', bt, ← aa, ← bb, vs,
            C₀.ten_assoc]
        have hm' : C₀.tgt (C₀.resM (vtx ![0]) L.k₂) =
            C₀.src (C₀.tenM (C₀.tenM a b) (C₀.one B)) := by
          simp only [C₀.tgt_resM, L.tgt_k₂, C₀.res_ten, C₀.res_deg, C₀.deg_zero, L.src_eX₀,
            C₀.src_tenM, C₀.src_one, as, bs]
        have e₂ : C₀.resM (vtx ![0]) (C₀.comp L.k₂ _ h₂) =
            C₀.comp (C₀.resM (vtx ![0]) L.k₂) (C₀.tenM (C₀.tenM a b) (C₀.one B)) hm' :=
          eg₂.trans (C₀.comp_congr rfl (congrArg (C₀.tenM · _) hex) _)
        rw [eg₁, C₀.comp_congr e₂ rfl h, C₀.assoc _ _ _ hm' hm]
        refine (C₀.comp_congr L.middle (congrArg (C₀.tenM _) hcx) _).trans
          (C₀.comp_congr rfl ?_ _)
        have k₀ : C₀.tgt (C₀.tenM b (C₀.one B)) = C₀.src (C₀.tenM (C₀.comp b' u hbu) v) := by
          rw [C₀.tgt_tenM, C₀.src_tenM, C₀.tgt_one, bt, C₀.src_comp, ← bb, vs]
        have k₁' : C₀.tgt b = C₀.src b' := bt.trans bb
        refine Eq.trans ?_ ((C₀.comp_congr (C₀.tenM_assoc a b (C₀.one B)) rfl _).trans
          (C₀.tenM_comp _ _ _ _ (at'.trans aa) k₀).symm).symm
        rw [ea]
        refine congrArg (C₀.tenM _) (Eq.trans ?_
          (C₀.tenM_comp b (C₀.comp b' u hbu) (C₀.one B) v
            (k₁'.trans (C₀.src_comp _ _ _).symm) (by rw [C₀.tgt_one, vs])))
        rw [C₀.one_comp', ← C₀.assoc b b' u k₁' hbu, C₀.comp_congr eb rfl, C₀.one_comp'])
  -- the moved coevaluation
  have hqu : C₀.tgt L.q = C₀.src (C₀.tenM r₁' r₂') := by rw [L.tgt_q, C₀.src_tenM, r₁s, r₂s]
  have hkr : C₀.tgt kC = C₀.src r := rs.symm
  have hcu : C.tgt L.c = C.src (U.mor (C₀.tenM r₁' r₂')) := by
    rw [L.tgt_c, U.src_mor, C₀.src_tenM, r₁s, r₂s, U.ob_ten]
  have hp : C.src (C.resM (vtx ![0]) L.f) = U.ob (C₀.src L.p) := by
    rw [C.src_resM, L.src_f, L.src_p, U.ob_res]
  have hq : C.src (C.resM (vtx ![0]) L.g) = U.ob (C₀.src L.o') := by
    rw [C.src_resM, L.src_g, L.src_o', U.ob_res]
  obtain ⟨bb₁, bb', bs₁, bt₁, b₀, b₁, bs', bt', b'₀, b'₁, hpb⟩ := P.exists_binding
    (f := L.f) (f' := L.f') (k := U.mor kE) (p := U.mor L.p) (o := U.mor L.o) (e := L.e)
    (x' := C.ten (U.ob B) (U.ob L.σB)) (z' := C.unit 0)
    rfl L.tgt_f rfl L.f₁ L.src_f' L.tgt_f' L.f'₀ L.f'₁ L.paste_f (hU L.isPath_p)
    (U.src_mor _) (by rw [U.tgt_mor, L.tgt_p, U.ob_ten]) (U.src_mor _)
    (by rw [U.tgt_mor, L.tgt_o, U.ob_unit]) hp
    (by rw [C.tgt_resM, L.tgt_f, C.res_deg, C.deg_zero]) L.src_e L.link_e (hU hkE)
    (by rw [U.src_mor, kEs, L.src_f]) (by rw [← U.mor_resM, kE₀]) (by rw [← U.mor_resM, kE₁])
  obtain ⟨bc, bc', bcs, bct, bc₀, bc₁, bcs', bct', bc'₀, bc'₁, hpc⟩ := P.exists_binding
    (f := L.g) (f' := L.g') (k := U.mor (C₀.comp kC r hkr)) (p := U.mor L.o')
    (o := U.mor (C₀.comp L.q _ hqu)) (e := C.comp L.c _ hcu) (x' := C.unit 0)
    (z' := C.ten (U.ob L.σB) (U.ob B))
    rfl L.tgt_g rfl L.g₁ L.src_g' L.tgt_g' L.g'₀ L.g'₁ L.paste_g (hU L.isPath_o')
    (U.src_mor _) (by rw [U.tgt_mor, L.tgt_o', U.ob_unit])
    (by rw [U.src_mor, C₀.src_comp])
    (by rw [U.tgt_mor, C₀.tgt_comp, C₀.tgt_tenM, r₁t, r₂t, U.ob_ten]) hq
    (by rw [C.tgt_resM, L.tgt_g, C.res_deg, C.deg_zero])
    ((C.src_comp _ _ _).trans L.src_c) (fun h h' => by
      have k : C.tgt (U.mor L.o') = C.src L.c := by
        rw [U.tgt_mor, L.tgt_o', U.ob_unit, L.src_c]
      have k' : C.tgt (C.resM (vtx ![0]) L.g) = C.src (U.mor L.q) := by
        rw [C.tgt_resM, L.tgt_g, C.res_deg, C.deg_zero, U.src_mor]
      have k'' : C.tgt (U.mor L.q) = C.src (U.mor (C₀.tenM r₁' r₂')) := by
        rw [U.tgt_mor, U.src_mor, hqu]
      rw [← C.assoc _ _ _ k hcu, C.comp_congr (L.link_c k k') rfl, C.assoc _ _ _ k' k'']
      exact C.comp_congr rfl (U.mor_comp _ _ hqu).symm _)
    (hU (P₀.isPath_comp hkr hkC hr)) (by rw [U.src_mor, C₀.src_comp, kCs, L.src_g])
    (by
      rw [← U.mor_resM]
      obtain ⟨g, eg⟩ := resM_comp_eq (vtx ![0]) hkr kC₀ r₀
      rw [eg, C₀.comp_one'])
    (by
      rw [← U.mor_resM]
      obtain ⟨g, eg⟩ := resM_comp_eq (vtx ![1]) hkr kC₁ r₁
      rw [eg])
  let D : ObjectCompanions P (U.ob B) :=
    { σB := U.ob L.σB, e := L.e, c := C.comp L.c _ hcu
      src_e := L.src_e, tgt_e := L.tgt_e, src_c := (C.src_comp _ _ _).trans L.src_c
      tgt_c := (C.tgt_comp _ _ _).trans
        (by rw [U.tgt_mor, C₀.tgt_tenM, r₁t, r₂t, U.ob_ten])
      e₁ := U.ob (C₀.tgt kE), c₁ := U.ob (C₀.tgt r), b := bb₁, b' := bb', bc := bc, bc' := bc'
      src_b := bs₁.trans (U.tgt_mor _), tgt_b := bt₁.trans (C.deg_unit), b₀ := b₀, b₁ := b₁
      src_b' := bs', tgt_b' := bt'.trans (U.tgt_mor _), b'₀ := b'₀, b'₁ := b'₁
      src_bc := bcs.trans (by rw [U.tgt_mor, C₀.tgt_comp]), tgt_bc := bct, bc₀ := bc₀, bc₁ := bc₁
      src_bc' := bcs'.trans C.deg_unit, tgt_bc' := bct'.trans (by rw [U.tgt_mor, C₀.tgt_comp])
      bc'₀ := bc'₀, bc'₁ := bc'₁
      pasting_b := fun h => ⟨C.one (C.deg 1 (C.unit 0)), by
        rw [C.src_one, C.tgt_degM, L.tgt_e], C.isIso_one _, by rw [C.comp_one', hpb h]⟩
      pasting_bc := fun h => ⟨C.one (C.deg 1 (C.unit 0)), by
        rw [C.tgt_one, C.src_degM, C.src_comp, L.src_c], C.isIso_one _,
          by rw [C.one_comp', hpc h]⟩
      hasUnitPath := by
        have h := PathClass.HasUnitPath.map U hU hK
        rwa [U.ob_ten, U.ob_ten, U.ob_deg] at h }
  let D₀ : Pairing C.toSquareData 0 :=
    ⟨U.ob B, U.ob L.σB, L.e, L.c, L.src_e, L.tgt_e, L.src_c, L.tgt_c⟩
  obtain ⟨i, i'⟩ := Pairing.isIso_snakes_comp_tenM D₀ (L.snake _) (L.snake' _)
    (r := U.mor r₁') (v := U.mor r₂') (P.isIso (hU hr₁)) (by rw [U.src_mor, r₁s])
    (by rw [U.tgt_mor, r₁t]) (P.isIso (hU hr₂)) (by rw [U.src_mor, r₂s])
    (by rw [U.tgt_mor, r₂t]) D.c D.src_c D.tgt_c
    (C.comp_congr rfl (U.mor_tenM _ _).symm _).symm
  obtain ⟨D', h₁', h₂', h₃', h₄'⟩ := D.exists_objectDuals i i'
  exact ⟨D', C₀.tgt kE, C₀.tgt r, h₁', h₂', h₃', h₄', he₀, he₁,
    by rw [← C₀.tgt_resM, r₀, C₀.tgt_one], by rw [← C₀.tgt_resM, r₁, C₀.tgt_tenM, r₁t, r₂t], hK⟩

end ObjectSources

end HigherCat.PointedMorita
