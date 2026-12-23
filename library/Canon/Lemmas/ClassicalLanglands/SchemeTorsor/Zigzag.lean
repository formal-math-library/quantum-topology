import Canon.Lemmas.SatakeTheory.Factorisation.TorsorPieces

/-!
# Families of torsors from a zigzag

Let bases be indexed by a preorder, contravariantly, and let every base be cut in open pieces that
are bases too.  A zigzag of indices `t 0 ≤ b 0 ≥ t 1 ≤ b 1 ≥ … ≥ t m` generates the preorder when
the index of every piece is above some `t j`, those `t j` below an index are successive, and an
index above `t i` and `t (i + 1)` is above `b i`.  Then torsors at the `t j` with common
restrictions at the `b i` extend to torsors at all indices with restrictions, and so do
isomorphisms.

## Main definitions and results

* `AlgebraicGeometry.SchemeTorsor.Zigzag`: a zigzag.
* `AlgebraicGeometry.SchemeTorsor.BaseSystem`, `Family`: the bases and the families on them.
* `AlgebraicGeometry.SchemeTorsor.Zigzag.Generates`: the pieces, over which the zigzag generates.
* `AlgebraicGeometry.SchemeTorsor.ZigzagFamily.family`: the extension of torsors.
* `AlgebraicGeometry.SchemeTorsor.Family.existsUnique_isos`: the extension of isomorphisms.
-/

noncomputable section

universe u v

open CategoryTheory
open SatakeTheory.Factorisation (IsPieces exists_mapOver_of_pieces exists_torsor_of_pieces
  mapOver_eq_of_pieces)

namespace AlgebraicGeometry.SchemeTorsor

/-- A zigzag of indices in a preorder. -/
structure Zigzag (N : Type v) [Preorder N] (m : ℕ) where
  /-- The lower indices. -/
  stage : Fin (m + 1) → N
  /-- The upper indices. -/
  mid : Fin m → N
  before_le (i : Fin m) : stage i.castSucc ≤ mid i
  after_le (i : Fin m) : stage i.succ ≤ mid i
  mid_le {i : Fin m} {n : N} : stage i.castSucc ≤ n → stage i.succ ≤ n → mid i ≤ n
  stage_le {j l j' : Fin (m + 1)} {n : N} :
    j ≤ l → l ≤ j' → stage j ≤ n → stage j' ≤ n → stage l ≤ n

namespace Zigzag

variable {N : Type v} [Preorder N] {m : ℕ} (Z : Zigzag N m) {n : N}

/-- The first lower index below an index. -/
theorem exists_first (hn : ∃ j, Z.stage j ≤ n) :
    ∃ c, Z.stage c ≤ n ∧ ∀ j, Z.stage j ≤ n → c ≤ j := by
  classical
  have hne : (Finset.univ.filter fun j => Z.stage j ≤ n).Nonempty :=
    hn.imp fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
  exact ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2,
    fun j hj => Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)⟩

/-- What holds at the first lower index below an index and passes through each step holds at all
that are below it. -/
theorem induction {c : Fin (m + 1)} (hc : Z.stage c ≤ n) (hmin : ∀ j, Z.stage j ≤ n → c ≤ j)
    {p : ∀ j, Z.stage j ≤ n → Prop} (first : p c hc)
    (step : ∀ (i : Fin m) (h₀ : Z.stage i.castSucc ≤ n) (h₁ : Z.stage i.succ ≤ n), p _ h₀ → p _ h₁)
    (j : Fin (m + 1)) (hj : Z.stage j ≤ n) : p j hj := by
  have start : ∀ j hj, c = j → p j hj := by
    rintro j hj rfl
    exact first
  induction j using Fin.induction with
  | zero => exact start 0 hj (le_antisymm (hmin 0 hj) (Fin.zero_le c))
  | succ i ih =>
    by_cases h : c = i.succ
    · exact start _ hj h
    · have h₀ := Z.stage_le (Fin.le_castSucc_iff.2 ((hmin _ hj).lt_of_ne h))
        i.castSucc_lt_succ.le hc hj
      exact step i h₀ hj (ih h₀)

end Zigzag

/-- Bases indexed by a preorder, with their restrictions. -/
structure BaseSystem (B : Scheme.{u}) (N : Type v) [Preorder N] where
  /-- The bases. -/
  obj : N → Over B
  /-- The restrictions. -/
  res {n n' : N} (h : n ≤ n') : obj n' ⟶ obj n
  res_refl (n : N) : res (le_refl n) = 𝟙 _
  res_res {n n' n'' : N} (h : n ≤ n') (h' : n' ≤ n'') : res h' ≫ res h = res (h.trans h')

variable {B : Scheme.{u}} {N : Type v} [Preorder N] {m : ℕ}

/-- Torsors on the bases with their restrictions. -/
structure Family (D : BaseSystem B N) (G : Over B) [GrpObj G] where
  /-- The torsors. -/
  torsor (n : N) : SchemeTorsor G (D.obj n)
  /-- The restrictions. -/
  restrict {n n' : N} (h : n ≤ n') : MapOver (D.res h) (torsor n') (torsor n)
  restrict_refl (n : N) : (restrict (le_refl n)).hom = 𝟙 _
  restrict_trans {n n' n'' : N} (h : n ≤ n') (h' : n' ≤ n'') :
    (restrict h').hom ≫ (restrict h).hom = (restrict (h.trans h')).hom

/-- Torsors at the indices of a zigzag with their restrictions. -/
structure ZigzagFamily (Z : Zigzag N m) (D : BaseSystem B N) (G : Over B) [GrpObj G] where
  /-- The torsors at the lower indices. -/
  bundle (j : Fin (m + 1)) : SchemeTorsor G (D.obj (Z.stage j))
  /-- The torsors at the upper indices. -/
  common (i : Fin m) : SchemeTorsor G (D.obj (Z.mid i))
  /-- The restriction from the lower index before. -/
  before (i : Fin m) : MapOver (D.res (Z.before_le i)) (common i) (bundle i.castSucc)
  /-- The restriction from the lower index after. -/
  after (i : Fin m) : MapOver (D.res (Z.after_le i)) (common i) (bundle i.succ)

/-- Every base is cut in open pieces at indices above a lower index of the zigzag. -/
structure Zigzag.Generates (Z : Zigzag N m) (D : BaseSystem B N) (α : Type) where
  /-- The index of a piece. -/
  part (a : α) (n : N) : N
  le_part (a : α) (n : N) : n ≤ part a n
  part_mono (a : α) {n n' : N} (h : n ≤ n') : part a n ≤ part a n'
  isPieces (n : N) : IsPieces fun a => D.res (le_part a n)
  exists_stage_le (a : α) (n : N) : ∃ j, Z.stage j ≤ part a n

variable {D : BaseSystem B N} {G : Over B} [GrpObj G] {Z : Zigzag N m} {α : Type}

/-- Compatible maps out of the pieces of a torsor come from one map of torsors. -/
theorem exists_desc_of_pieces {Y Y' : Over B} {V : α → Over B} {j : ∀ a, V a ⟶ Y} (hj : IsPieces j)
    {P : SchemeTorsor G Y} {Pp : ∀ a, SchemeTorsor G (V a)} (q : ∀ a, MapOver (j a) (Pp a) P)
    {Q : SchemeTorsor G Y'} {g : Y ⟶ Y'} {g' : ∀ a, V a ⟶ Y'} (w : ∀ a, j a ≫ g = g' a)
    (r : ∀ a, MapOver (g' a) (Pp a) Q) :
    ∃ f : MapOver g P Q, ∀ a, (q a).hom ≫ f.hom = (r a).hom := by
  obtain rfl : (fun a => j a ≫ g) = g' := funext w
  exact exists_mapOver_of_pieces hj q g r

namespace ZigzagFamily

variable (E : ZigzagFamily Z D G)

/-- A torsor at an index with its maps to those of the zigzag. -/
structure At (n : N) where
  /-- The torsor. -/
  tot : SchemeTorsor G (D.obj n)
  /-- Its map to the torsor at a lower index. -/
  toStage (j : Fin (m + 1)) (h : Z.stage j ≤ n) : MapOver (D.res h) tot (E.bundle j)
  exists_mid (i : Fin m) (h₀ : Z.stage i.castSucc ≤ n) (h₁ : Z.stage i.succ ≤ n) :
    ∃ e : MapOver (D.res (Z.mid_le h₀ h₁)) tot (E.common i),
      e.hom ≫ (E.before i).hom = (toStage _ h₀).hom ∧ e.hom ≫ (E.after i).hom = (toStage _ h₁).hom

variable {n n' n'' : N}

/-- There is a torsor at every index above a lower one. -/
theorem nonempty_at (hn : ∃ j, Z.stage j ≤ n) : Nonempty (E.At n) := by
  classical
  obtain ⟨c, hc, hmin⟩ := Z.exists_first hn
  let P := (E.bundle c).pullback (D.res hc)
  let p (j : Fin (m + 1)) (e : c = j) (h : Z.stage j ≤ n) : MapOver (D.res h) P (E.bundle j) := by
    subst e
    exact MapOver.ofPullback _ _
  have first {i : Fin m} (h₁ : Z.stage i.succ ≤ n) (h₀ : ¬ Z.stage i.castSucc ≤ n) : c = i.succ :=
    (hmin _ h₁).eq_of_not_lt fun h =>
      h₀ (Z.stage_le (Fin.le_castSucc_iff.2 h) i.castSucc_lt_succ.le hc h₁)
  let t : ∀ j, (h : Z.stage j ≤ n) → MapOver (D.res h) P (E.bundle j) :=
    Fin.induction (fun h => p 0 (le_antisymm (hmin 0 h) (Fin.zero_le c)) h) fun i ih h =>
      if h₀ : Z.stage i.castSucc ≤ n then
        ((E.before i).lift (ih h₀) (D.res (Z.mid_le h₀ h)) (D.res_res _ _)).compOver (E.after i)
          (D.res_res _ _)
      else p i.succ (first h h₀) h
  refine ⟨⟨P, t, fun i h₀ h₁ => ⟨(E.before i).lift (t _ h₀) (D.res (Z.mid_le h₀ h₁))
    (D.res_res _ _), MapOver.lift_hom_fst _ _ _ _, ?_⟩⟩⟩
  have : t i.succ h₁ = ((E.before i).lift (t _ h₀) (D.res (Z.mid_le h₀ h₁))
      (D.res_res _ _)).compOver (E.after i) (D.res_res _ _) := by
    simp only [t, Fin.induction_succ]
    exact dif_pos h₀
  rw [this]
  rfl

variable {E}

/-- A map between torsors at two indices that keeps the maps to the lower indices. -/
def At.Keeps (A : E.At n) (A' : E.At n') (h : n ≤ n') (r : MapOver (D.res h) A'.tot A.tot) : Prop :=
  ∀ j (hj : Z.stage j ≤ n), r.hom ≫ (A.toStage j hj).hom = (A'.toStage j (hj.trans h)).hom

/-- Above a lower index a keeping map exists along every restriction. -/
theorem At.exists_keeps (hn : ∃ j, Z.stage j ≤ n) (A : E.At n) (A' : E.At n') (h : n ≤ n') :
    ∃ r, A.Keeps A' h r := by
  obtain ⟨c, hc, hmin⟩ := Z.exists_first hn
  refine ⟨(A.toStage c hc).lift (A'.toStage c (hc.trans h)) (D.res h) (D.res_res _ _),
    Z.induction hc hmin (MapOver.lift_hom_fst _ _ _ _) fun i h₀ h₁ ih => ?_⟩
  obtain ⟨e, he₀, he₁⟩ := A.exists_mid i h₀ h₁
  obtain ⟨e', he₀', he₁'⟩ := A'.exists_mid i (h₀.trans h) (h₁.trans h)
  have key : MapOver.compOver _ e (D.res_res _ _) = e' := (E.before i).hom_ext_of_comp (by
    refine (Category.assoc _ _ _).trans ?_
    rw [he₀, he₀']
    exact ih)
  rw [← he₁, ← he₁', ← key]
  exact (Category.assoc _ _ _).symm

/-- Above a lower index keeping maps are unique. -/
theorem At.Keeps.unique (hn : ∃ j, Z.stage j ≤ n) {A : E.At n} {A' : E.At n'} {h : n ≤ n'} {r r'}
    (hr : A.Keeps A' h r) (hr' : A.Keeps A' h r') : r = r' :=
  hn.elim fun c hc => MapOver.hom_ext_of_comp _ ((hr c hc).trans (hr' c hc).symm)

variable (E) (C : Z.Generates D α)

/-- A torsor at an index with those on its pieces. -/
structure Glued (n : N) where
  /-- The torsor. -/
  tot : SchemeTorsor G (D.obj n)
  /-- The torsors on the pieces. -/
  piece (a : α) : E.At (C.part a n)
  /-- Their maps to the torsor. -/
  toTot (a : α) : MapOver (D.res (C.le_part a n)) (piece a).tot tot

/-- There is a torsor at every index. -/
theorem nonempty_glued [Finite α] [Flat G.hom] [LocallyOfFinitePresentation G.hom] (n : N) :
    Nonempty (E.Glued C n) := by
  let A a : E.At (C.part a n) := (E.nonempty_at (C.exists_stage_le a n)).some
  obtain ⟨P, hP⟩ := exists_torsor_of_pieces (C.isPieces n) fun a => (A a).tot
  exact ⟨⟨P, A, fun a => (hP a).some⟩⟩

variable {E C}

/-- A torsor at an index maps to those at the lower indices below. -/
theorem Glued.exists_toStage (A : E.Glued C n) (j : Fin (m + 1)) (h : Z.stage j ≤ n) :
    ∃ t : MapOver (D.res h) A.tot (E.bundle j), ∀ a, (A.toTot a).hom ≫ t.hom =
      ((A.piece a).toStage j (h.trans (C.le_part a n))).hom :=
  exists_desc_of_pieces (C.isPieces n) A.toTot (fun _ => D.res_res _ _) _

/-- A map between torsors at two indices that keeps the maps to the lower indices on the pieces. -/
def Glued.Keeps (A : E.Glued C n) (A' : E.Glued C n') (h : n ≤ n')
    (r : MapOver (D.res h) A'.tot A.tot) : Prop :=
  ∀ a, ∃ s, (A.piece a).Keeps (A'.piece a) (C.part_mono a h) s ∧
    (A'.toTot a).hom ≫ r.hom = s.hom ≫ (A.toTot a).hom

/-- A keeping map exists along every restriction. -/
theorem Glued.exists_keeps (A : E.Glued C n) (A' : E.Glued C n') (h : n ≤ n') :
    ∃ r, A.Keeps A' h r := by
  choose s hs using fun a =>
    (A.piece a).exists_keeps (C.exists_stage_le a n) (A'.piece a) (C.part_mono a h)
  obtain ⟨r, hr⟩ := exists_desc_of_pieces (C.isPieces n') A'.toTot (Q := A.tot) (g := D.res h)
    (fun _ => D.res_res _ _) fun a => (s a).compOver (A.toTot a) (D.res_res _ _)
  exact ⟨r, fun a => ⟨s a, hs a, hr a⟩⟩

/-- Keeping maps are unique. -/
theorem Glued.Keeps.unique {A : E.Glued C n} {A' : E.Glued C n'} {h : n ≤ n'} {r r'}
    (hr : A.Keeps A' h r) (hr' : A.Keeps A' h r') : r = r' :=
  mapOver_eq_of_pieces (C.isPieces n') A'.toTot fun a => by
    obtain ⟨s, hs, e⟩ := hr a
    obtain ⟨s', hs', e'⟩ := hr' a
    rw [e, e', hs.unique (C.exists_stage_le a n) hs']

/-- An identity keeps the maps. -/
theorem Glued.keeps_id (A : E.Glued C n) : A.Keeps A le_rfl (MapOver.idMap _ (D.res_refl n)) :=
  fun _ => ⟨MapOver.idMap _ (D.res_refl _), fun _ _ => Category.id_comp _,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- Composites of keeping maps are keeping. -/
theorem Glued.Keeps.comp {A : E.Glued C n} {A' : E.Glued C n'} {A'' : E.Glued C n''} {h : n ≤ n'}
    {h' : n' ≤ n''} {r r'} (hr : A.Keeps A' h r) (hr' : A'.Keeps A'' h' r') :
    A.Keeps A'' (h.trans h') (r'.compOver r (D.res_res h h')) := fun a => by
  obtain ⟨s, hs, e⟩ := hr a
  obtain ⟨s', hs', e'⟩ := hr' a
  refine ⟨s'.compOver s (D.res_res _ _), fun j hj => ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hs j hj)).trans (hs' j _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e').trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans (Category.assoc _ _ _).symm)))

variable [Finite α] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

variable (E C)

/-- The chosen torsor. -/
def atIndex (n : N) : E.Glued C n :=
  (E.nonempty_glued C n).some

/-- The restriction between the chosen torsors keeps the maps to the lower indices. -/
theorem keeps_choose (h : n ≤ n') : (E.atIndex C n).Keeps (E.atIndex C n') h
    ((E.atIndex C n).exists_keeps (E.atIndex C n') h).choose :=
  ((E.atIndex C n).exists_keeps (E.atIndex C n') h).choose_spec

/-- **The extension of a zigzag of torsors to all indices.** -/
def family : Family D G where
  torsor n := (E.atIndex C n).tot
  restrict h := ((E.atIndex C _).exists_keeps (E.atIndex C _) h).choose
  restrict_refl n := congrArg (·.hom) ((E.keeps_choose C (le_refl n)).unique
    (E.atIndex C n).keeps_id)
  restrict_trans h h' := congrArg (·.hom)
    (((E.keeps_choose C h).comp (E.keeps_choose C h')).unique (E.keeps_choose C (h.trans h')))

/-- The torsor of the extension at a lower index is the given one. -/
def stageIso (j : Fin (m + 1)) : (E.family C).torsor (Z.stage j) ≅ E.bundle j :=
  ((E.atIndex C _).exists_toStage j le_rfl).choose.toIso (D.res_refl _)

/-- The restriction to an index followed by the identification at a lower index is the map of the
pieces. -/
theorem toTot_restrict_stageIso {j : Fin (m + 1)} (h : Z.stage j ≤ n) (a : α) :
    ((E.atIndex C n).toTot a).hom ≫ ((E.family C).restrict h).hom ≫ (E.stageIso C j).hom.hom =
      (((E.atIndex C n).piece a).toStage j (h.trans (C.le_part a n))).hom := by
  obtain ⟨s, hs, e⟩ := E.keeps_choose C h a
  have e' := ((E.atIndex C (Z.stage j)).exists_toStage j le_rfl).choose_spec a
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) e').trans (hs j _))))

/-- The torsor of the extension at an upper index is the given one, with its restrictions. -/
theorem exists_midIso (i : Fin m) :
    ∃ f : (E.family C).torsor (Z.mid i) ≅ E.common i,
      f.hom.hom ≫ (E.before i).hom =
          ((E.family C).restrict (Z.before_le i)).hom ≫ (E.stageIso C i.castSucc).hom.hom ∧
        f.hom.hom ≫ (E.after i).hom =
          ((E.family C).restrict (Z.after_le i)).hom ≫ (E.stageIso C i.succ).hom.hom := by
  let A := E.atIndex C (Z.mid i)
  choose e he₀ he₁ using fun a => (A.piece a).exists_mid i ((Z.before_le i).trans (C.le_part a _))
    ((Z.after_le i).trans (C.le_part a _))
  obtain ⟨f, hf⟩ := exists_desc_of_pieces (C.isPieces (Z.mid i)) A.toTot
    (fun _ => D.res_res (le_refl (Z.mid i)) _) e
  refine ⟨f.toIso (D.res_refl _), ?_, ?_⟩
  · exact ((C.isPieces (Z.mid i)).torsor A.toTot).hom_ext fun a =>
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hf a)).trans
        ((he₀ a).trans (E.toTot_restrict_stageIso C _ a).symm))
  · exact ((C.isPieces (Z.mid i)).torsor A.toTot).hom_ext fun a =>
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hf a)).trans
        ((he₁ a).trans (E.toTot_restrict_stageIso C _ a).symm))

end ZigzagFamily

namespace Family

variable {T T' : Family D G}

/-- Isomorphisms of the torsors at two comparable indices that commute with restriction. -/
def Commutes {n n' : N} (h : n ≤ n') (f : T.torsor n ≅ T'.torsor n)
    (f' : T.torsor n' ≅ T'.torsor n') : Prop :=
  f'.hom.hom ≫ (T'.restrict h).hom = (T.restrict h).hom ≫ f.hom.hom

/-- Inverse isomorphisms commute with restriction too. -/
theorem Commutes.inv {n n' : N} {h : n ≤ n'} {f : T.torsor n ≅ T'.torsor n}
    {f' : T.torsor n' ≅ T'.torsor n'} (e : Commutes h f f') : Commutes h f.symm f'.symm := by
  have e₁ : f.hom.hom ≫ f.inv.hom = 𝟙 _ := congrArg Hom.hom f.hom_inv_id
  have e₂ : f'.inv.hom ≫ f'.hom.hom = 𝟙 _ := congrArg Hom.hom f'.inv_hom_id
  change f'.inv.hom ≫ (T.restrict h).hom = (T'.restrict h).hom ≫ f.inv.hom
  rw [← Category.comp_id (T.restrict h).hom, ← e₁, ← reassoc_of% (show _ = _ from e),
    reassoc_of% e₂]

/-- An isomorphism at an index restricts to every index above. -/
theorem exists_commutes {n n' : N} (h : n ≤ n') (f : T.torsor n ≅ T'.torsor n) :
    ∃ f', Commutes h f f' :=
  ⟨((T'.restrict h).lift ((T.restrict h).compOver (MapOver.ofIso f) (Category.comp_id (D.res h)))
      (𝟙 _) (Category.id_comp (D.res h))).toIso rfl,
    MapOver.lift_hom_fst _ _ _ (Category.id_comp (D.res h))⟩

/-- The restriction of an isomorphism is unique. -/
theorem Commutes.unique {n n' : N} {h : n ≤ n'} {f : T.torsor n ≅ T'.torsor n}
    {f₁ f₂ : T.torsor n' ≅ T'.torsor n'} (h₁ : Commutes h f f₁) (h₂ : Commutes h f f₂) : f₁ = f₂ :=
  Iso.ext (Hom.ext ((T'.restrict h).isPullback.hom_ext (h₁.trans h₂.symm)
    (f₁.hom.hom_proj.trans f₂.hom.hom_proj.symm)))

/-- Restrictions of isomorphisms compose. -/
theorem Commutes.trans {n n' n'' : N} {h : n ≤ n'} {h' : n' ≤ n''} {f : T.torsor n ≅ T'.torsor n}
    {f' : T.torsor n' ≅ T'.torsor n'} {f'' : T.torsor n'' ≅ T'.torsor n''} (e : Commutes h f f')
    (e' : Commutes h' f' f'') : Commutes (h.trans h') f f'' := by
  refine (congrArg (f''.hom.hom ≫ ·) (T'.restrict_trans h h').symm).trans ?_
  rw [← Category.assoc, e', Category.assoc, e, ← Category.assoc, T.restrict_trans]

/-- If an isomorphism restricts in two steps, its restriction restricts to the second. -/
theorem Commutes.of_trans {n n' n'' : N} {h : n ≤ n'} (h' : n' ≤ n'')
    {f : T.torsor n ≅ T'.torsor n} {f' : T.torsor n' ≅ T'.torsor n'}
    {f'' : T.torsor n'' ≅ T'.torsor n''} (e : Commutes h f f')
    (e' : Commutes (h.trans h') f f'') : Commutes h' f' f'' := by
  obtain ⟨g, hg⟩ := exists_commutes h' f'
  rwa [e'.unique (e.trans hg)]

/-- Isomorphisms with the same restrictions to all pieces are equal. -/
theorem eq_of_commutes_part (C : Z.Generates D α) {n : N} {f f' : T.torsor n ≅ T'.torsor n}
    {g : ∀ a, T.torsor (C.part a n) ≅ T'.torsor (C.part a n)}
    (h : ∀ a, Commutes (C.le_part a n) f (g a)) (h' : ∀ a, Commutes (C.le_part a n) f' (g a)) :
    f = f' :=
  Iso.ext (Hom.ext (((C.isPieces n).torsor fun a => T.restrict (C.le_part a n)).hom_ext fun a =>
    (h a).symm.trans (h' a)))

/-- Isomorphisms on the pieces come from one. -/
theorem exists_commutes_part (C : Z.Generates D α) {n : N}
    (g : ∀ a, T.torsor (C.part a n) ≅ T'.torsor (C.part a n)) :
    ∃ f : T.torsor n ≅ T'.torsor n, ∀ a, Commutes (C.le_part a n) f (g a) := by
  obtain ⟨f, hf⟩ := exists_desc_of_pieces (C.isPieces n) (fun a => T.restrict (C.le_part a n))
    (Q := T'.torsor n) (g := 𝟙 _) (fun _ => Category.comp_id _) fun a =>
      (MapOver.ofIso (g a)).compOver (T'.restrict (C.le_part a n)) (Category.id_comp _)
  exact ⟨f.toIso rfl, fun a => (hf a).symm⟩

/-- **Isomorphisms of the torsors of a zigzag extend uniquely**: those at the lower indices that
have common restrictions at the upper ones are part of one family at all indices. -/
theorem existsUnique_isos (C : Z.Generates D α)
    (f : ∀ j, T.torsor (Z.stage j) ≅ T'.torsor (Z.stage j))
    (hf : ∀ i, ∃ e, Commutes (Z.before_le i) (f i.castSucc) e ∧
      Commutes (Z.after_le i) (f i.succ) e) :
    ∃! φ : ∀ n, T.torsor n ≅ T'.torsor n,
      (∀ n n' (h : n ≤ n'), Commutes h (φ n) (φ n')) ∧ ∀ j, φ (Z.stage j) = f j := by
  have key : ∀ n, (∃ j, Z.stage j ≤ n) → ∃ g, ∀ j (hj : Z.stage j ≤ n), Commutes hj (f j) g := by
    intro n hn
    obtain ⟨c, hc, hmin⟩ := Z.exists_first hn
    obtain ⟨g, hg⟩ := exists_commutes hc (f c)
    refine ⟨g, Z.induction hc hmin hg fun i h₀ h₁ ih => ?_⟩
    obtain ⟨e, he₀, he₁⟩ := hf i
    exact he₁.trans (he₀.of_trans (Z.mid_le h₀ h₁) ih)
  choose g hg using fun n a => key (C.part a n) (C.exists_stage_le a n)
  choose φ hφ using fun n => exists_commutes_part C (g n)
  have hself : ∀ j, φ (Z.stage j) = f j := fun j =>
    eq_of_commutes_part C (hφ _) fun a => hg _ a j (C.le_part a _)
  have hpart : ∀ {n n'} (h : n ≤ n') a, Commutes (C.part_mono a h) (g n a) (g n' a) :=
    fun {n n'} h a => by
      obtain ⟨j, hj⟩ := C.exists_stage_le a n
      exact (hg n a j hj).of_trans _ (hg n' a j (hj.trans (C.part_mono a h)))
  have hcomm : ∀ n n' (h : n ≤ n'), Commutes h (φ n) (φ n') := fun n n' h => by
    obtain ⟨ψ, hψ⟩ := exists_commutes h (φ n)
    rwa [eq_of_commutes_part C (hφ n') fun a =>
      hψ.of_trans (C.le_part a n') ((hφ n a).trans (hpart h a))]
  refine ⟨φ, ⟨hcomm, hself⟩, fun ψ hψ => funext fun n =>
    eq_of_commutes_part C (fun a => ?_) (hφ n)⟩
  obtain ⟨j, hj⟩ := C.exists_stage_le a n
  exact (hψ.2 j ▸ hψ.1 _ _ hj).unique (hg n a j hj) ▸ hψ.1 _ _ _

end Family

end AlgebraicGeometry.SchemeTorsor
