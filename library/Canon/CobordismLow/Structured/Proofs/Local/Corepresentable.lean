import Canon.CobordismLow.Structured.Proofs.Local.Evaluation

/-!
# Local subdiagrams of the corepresentable diagrams in several directions

In `corep(⟨r⟩, k)` with `r ≠ 1` the proper faces are local, and so are two intervals with a
common end in any direction.  Hence a convex set of faces which contains the short ones, with at
most one label and at most two adjacent vertices in each direction, is local: a subdiagram which
depends monotonically on labels and spans and contains the unit cells is local.

## Main results

* `CobordismLow.Local.isLocal_boundary`: the boundary for `r ≠ 1`.
* `CobordismLow.Local.isLocal_twoIntervals`: two intervals with a common end in one direction.
* `CobordismLow.Local.isLocal_part_of_short`, `isLocal_of_slabs`: convex families containing the
  short faces.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace CobordismLow.Local

variable {N r p : ℕ} {k q : Fin N → SimplexCategory} {d : Index N}

/-- The inert map keeping one label. -/
def singleLabel (β : Fin r) : Fin 1 ↪ Fin r :=
  ⟨fun _ ↦ β, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The embeddings of all vertices. -/
abbrev allVertices (k : Fin N → SimplexCategory) (i : Fin N) :
    Fin ((k i).len + 1) ↪o Fin ((k i).len + 1) :=
  (OrderIso.refl _).toOrderEmbedding

/-- The inert map keeping all vertices and one label is the Segal morphism. -/
theorem faceHom_singleLabel (β : Fin r) :
    faceHom (allVertices k) (singleLabel β) = segalIndex r k β := by
  refine Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j ↦ ?_))) rfl
  change Fin (r + 1) at j
  change Function.extend (fun i ↦ (singleLabel β i).succ) Fin.succ (fun _ ↦ (0 : Fin 2)) j =
    if j.val = β.succ.val then 1 else 0
  have hi : Function.Injective fun i ↦ (singleLabel β i).succ :=
    (Fin.succ_injective _).comp (singleLabel β).injective
  split_ifs with h
  · obtain rfl : j = (singleLabel β 0).succ := Fin.ext h
    exact hi.extend_apply _ _ 0
  · exact Function.extend_apply' _ _ _ fun ⟨i, hij⟩ ↦ h (by rw [← hij]; rfl)

/-- The inert map keeping all labels is the map of a map of multi-indices. -/
theorem faceHom_refl (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((k i).len + 1)) (g : q ⟶ k)
    (h : ∀ i x, (g i).toOrderHom x = v i x) :
    faceHom v (Function.Embedding.refl (Fin r)) = vertexIndex r g := by
  refine Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j ↦ ?_)))
    (Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun x ↦ (h i x).symm))))
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ (j : Fin (r + 1))
  · refine Function.extend_apply' Fin.succ (fun _ ↦ (0 : Fin (r + 1))) (0 : Fin (r + 1)) ?_
    exact fun ⟨_, hij⟩ ↦ Fin.succ_ne_zero _ hij
  · exact (Fin.succ_injective r).extend_apply Fin.succ (fun _ ↦ (0 : Fin (r + 1))) i

/-- Maps of corepresentable diagrams compose contravariantly. -/
theorem corepMap_comp {d d' d'' : Index N} (f : d ⟶ d') (g : d' ⟶ d'') :
    corepMap g ≫ corepMap f = corepMap (f ≫ g) := by
  change Functor.whiskerRight _ _ ≫ Functor.whiskerRight _ _ = Functor.whiskerRight _ _
  rw [← Functor.whiskerRight_comp, ← Functor.map_comp]
  rfl

/-- No face gives the empty subdiagram. -/
theorem part_bot (r : ℕ) (k : Fin N → SimplexCategory) :
    part (⊥ : LowerSet (Face r k)) = Sub.empty _ :=
  Sub.ext fun _ ↦ Iff.rfl

/-- The faces without labels. -/
def noLabels (r : ℕ) (k : Fin N → SimplexCategory) : LowerSet (Face r k) where
  carrier := {G | G.2 = ∅}
  lower' _ _ hle h := Finset.subset_empty.1 (hle.2.trans (le_of_eq h))

/-- The faces with at most one label. -/
def thin (r : ℕ) (k : Fin N → SimplexCategory) : LowerSet (Face r k) where
  carrier := {G | G.2.card ≤ 1}
  lower' _ _ hle h := (Finset.card_le_card hle.2).trans h

/-- The faces with at most one label and at most two adjacent vertices in each direction. -/
def short (r : ℕ) (k : Fin N → SimplexCategory) : LowerSet (Face r k) where
  carrier := {G | G.2.card ≤ 1 ∧ ∀ i, ∀ a ∈ G.1 i, ∀ b ∈ G.1 i, b.val ≤ a.val + 1}
  lower' _ _ hle h := ⟨(Finset.card_le_card hle.2).trans h.1,
    fun i a ha b hb ↦ h.2 i a (hle.1 i ha) b (hle.1 i hb)⟩

/-- The empty diagram is local in the part without labels. -/
theorem isLocal_bot_noLabels (r : ℕ) (k : Fin N → SimplexCategory) :
    IsLocal (Sub.homOfLE (part_mono (bot_le : (⊥ : LowerSet (Face r k)) ≤ noLabels r k))) := by
  refine isLocal_part_attach (allVertices k)
    (⟨Fin.elim0, fun i ↦ i.elim0⟩ : Fin 0 ↪ Fin r) bot_le (Finset.map_eq_empty.2 rfl)
    (fun G hG ↦ Or.inr ⟨?_, ?_⟩) ?_
  · intro i x _
    exact Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩
  · exact (show G.2 = ∅ from hG) ▸ Finset.empty_subset _
  · rw [show pullFaces _ _ (⊥ : LowerSet (Face r k)) = (⊥ : LowerSet (Face 0 k)) from
      SetLike.ext fun _ ↦ Iff.rfl, part_bot]
    exact isLocal_empty_corep k

/-- The faces with at most one label are local. -/
theorem isLocal_thin (r : ℕ) (k : Fin N → SimplexCategory) : IsLocal (part (thin r k)).ι := by
  let v := allVertices k
  let φ := sigmaDesc fun β : Fin r ↦ faceMap v (singleLabel β)
  let V := part (noLabels r k)
  let W := part (thin r k)
  have hφ : ∀ {d : Index N} {l}
      (z : ((sigmaDiagram fun _ : Fin r ↦ corep (Index.mk 1 k)).obj d).obj l),
      W.Mem ((φ.app d).app l z) := by
    rintro d l ⟨β, x⟩
    refine (congrArg (· ∈ thin r k)
      (face_faceHom_comp (d := d) v (singleLabel β) x)).mpr ?_
    exact (Finset.card_map _).trans_le (Finset.card_le_univ _)
  have hVW : V ≤ W := part_mono fun G hG ↦ by
    change G.2.card ≤ 1
    simp [show G.2 = ∅ from hG]
  have hpre : ∀ {d : Index N} {l} (β : Fin r) (x : ((corep (Index.mk 1 k)).obj d).obj l),
      V.Mem ((φ.app d).app l ⟨β, x⟩) ↔ (face (d := d) x).2 = ∅ := fun {d _} β x ↦
    (iff_of_eq (congrArg (· ∈ noLabels r k)
      (face_faceHom_comp (d := d) v (singleLabel β) x))).trans Finset.map_eq_empty
  have sq : IsPushout (Sub.lift ((Sub.preimage φ V).ι ≫ φ) V fun z ↦ z.2) (Sub.preimage φ V).ι
      (Sub.homOfLE hVW) (Sub.lift φ W hφ) := by
    refine Sub.isPushout_attach φ hVW hφ (fun {d l} z hz ↦ ?_) (fun {d l} y y' hy hy' e ↦ ?_)
    · rcases (face (d := d) z).2.eq_empty_or_nonempty with h | ⟨β, hβ⟩
      · exact Or.inl h
      · obtain ⟨g, hg⟩ := exists_faceHom_comp (d := d) v (singleLabel β) (f := z)
          ⟨fun i x _ ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩, fun γ hγ ↦ Finset.mem_map.2
            ⟨0, Finset.mem_univ _, (Finset.card_le_one.1 hz γ hγ β hβ).symm⟩⟩
        exact Or.inr ⟨⟨β, g⟩, hg⟩
    · obtain ⟨β, x⟩ := y
      obtain ⟨β', x'⟩ := y'
      have h := (congrArg Prod.snd (face_faceHom_comp (d := d) v (singleLabel β) x)).symm.trans
        ((congrArg (fun f ↦ (face (d := d) f).2) e).trans
          (congrArg Prod.snd (face_faceHom_comp (d := d) v (singleLabel β') x')))
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 fun h0 ↦ hy ((hpre β x).2 h0)
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1
        ((Finset.ext_iff.1 h (singleLabel β i)).1 (Finset.mem_map_of_mem _ hi))
      obtain rfl : β' = β := hj
      exact congrArg (Sigma.mk β')
        (faceHom_comp_injective (d := d) v (singleLabel β') e)
  let E := part (noLabels 1 k)
  let e := Sub.lift (sigmaMap fun _ : Fin r ↦ E.ι) (Sub.preimage φ V) fun {d l} z ↦
    (hpre z.1 z.2.1).2 z.2.2
  have : IsIso e := by
    refine Sub.isIso_lift _ _ _ (fun {d l} ↦ ?_) fun {d l} z hz ↦
      ⟨⟨z.1, z.2, (hpre z.1 z.2).1 hz⟩, rfl⟩
    rintro ⟨β, x⟩ ⟨β', x'⟩ h
    obtain rfl : β = β' := congrArg Sigma.fst h
    exact congrArg (Sigma.mk β) (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))
  let a := Sub.lift ((Sub.preimage φ V).ι ≫ φ) V fun z ↦ z.2
  have ha : IsLocal a := by
    refine (isLocal_of_isIso e).of_comp_left ?_
    let B := part (⊥ : LowerSet (Face 1 k))
    have hB : IsLocal (sigmaMap fun _ : Fin r ↦
        Sub.homOfLE (part_mono (bot_le : (⊥ : LowerSet (Face 1 k)) ≤ noLabels 1 k))) :=
      isLocal_sigmaMap _ fun _ ↦ isLocal_bot_noLabels 1 k
    refine hB.of_comp_left ?_
    let j : (sigmaDiagram fun _ : Fin r ↦ B.toDiagram) ⟶
        (part (⊥ : LowerSet (Face r k))).toDiagram :=
      { app := fun d ↦
          { app := fun l ↦ ↾fun z ↦ z.2.2.elim
            naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.2.elim }
        naturality := fun _ _ _ ↦ SSet.hom_ext fun _ ↦
          ConcreteCategory.hom_ext _ _ fun z ↦ z.2.2.elim }
    have : IsIso j := Sub.isIso_of_isEmpty j (fun _ _ ↦ ⟨fun z ↦ z.2.2⟩) fun _ _ ↦ ⟨fun z ↦ z.2⟩
    refine (congrArg IsLocal ?_).mp ((isLocal_of_isIso j).comp (isLocal_bot_noLabels r k))
    exact NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ z.2.2.elim)
  have hd : IsLocal (Sub.lift φ W hφ) :=
    IsLocal.pushout_map (IsPushout.of_horiz_isIso ⟨by simp⟩ :
        IsPushout (𝟙 _) (Sub.preimage φ V).ι (Sub.preimage φ V).ι (𝟙 _)) sq
      (p := 𝟙 _) (q := a) (r := 𝟙 _) (by simp [a]) (by simp) (sq.w.symm) (by simp)
      (isLocal_of_isIso _) ha (isLocal_of_isIso _)
  refine hd.of_comp_left ?_
  rw [Sub.lift_ι]
  have hφ' : φ = sigmaDesc fun β : Fin r ↦ corepMap (segalIndex r k β) :=
    congrArg (fun f ↦ sigmaDesc f) (funext fun β ↦ congrArg corepMap (faceHom_singleLabel β))
  exact hφ' ▸ isLocal_sigmaDesc_segal r k

/-- For `r ≠ 1` the proper faces of `(⟨r⟩, k)` are local. -/
theorem isLocal_boundary (hr : r ≠ 1) (k : Fin N → SimplexCategory) :
    IsLocal (part (boundary r k)).ι := by
  generalize hM : r + size k = M
  induction M using Nat.strong_induction_on generalizing r k with
  | _ M ih =>
    obtain ⟨s, hs, hsι, hmem⟩ : ∃ s : LowerSet (Face r k), s ≤ boundary r k ∧
        IsLocal (part s).ι ∧ ∀ G, G ∉ s → G.2.card ≠ 1 := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact ⟨⊥, bot_le, part_bot 0 k ▸ isLocal_empty_corep k, fun G _ ↦ by
          simp [Finset.eq_empty_of_isEmpty G.2]⟩
      · refine ⟨thin r k, fun G hG e ↦ ?_, isLocal_thin r k, fun G hG h ↦ hG h.le⟩
        have : G.2.card = r := by rw [e]; exact (Finset.card_univ).trans (Fintype.card_fin r)
        have : G.2.card ≤ 1 := hG
        omega
    refine (isLocal_part_of_boundary hs fun G hG hGs hne ↦ ?_).of_comp_left
      (by rw [Sub.homOfLE_ι]; exact hsι)
    refine ih _ ?_ (hmem G hGs) _ rfl
    have hL : G.2.card ≤ r := (Finset.card_le_univ _).trans (Fintype.card_fin _).le
    have := size_faceIndex_le G
    rw [← hM]
    by_contra hlt
    refine hG (Prod.ext (funext fun i ↦ Finset.eq_univ_of_forall fun x ↦ by_contra fun hx ↦ ?_)
      (Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)))
    have := size_faceIndex_lt (hne i) hx
    omega

/-! ### The Segal condition in one direction -/

/-- The faces whose vertices in direction `i` lie on one side of `c`. -/
def twoIntervals (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N) (c : ℕ) :
    LowerSet (Face r k) where
  carrier := {G | (∀ a ∈ G.1 i, a.val ≤ c) ∨ ∀ a ∈ G.1 i, c ≤ a.val}
  lower' _ _ hle h := h.imp (fun h a ha ↦ h a (hle.1 i ha)) fun h a ha ↦ h a (hle.1 i ha)

/-- Two intervals form a convex set. -/
theorem isConvex_twoIntervals (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N) (c : ℕ) :
    IsConvex (twoIntervals r k i c) := fun _ hG _ _ ha hb ↦
  hG.imp (fun h _ hx ↦ (Fin.val_le_of_le (Finset.mem_Icc.1 hx).2).trans (h _ (hb i)))
    fun h _ hx ↦ (h _ (ha i)).trans (Fin.val_le_of_le (Finset.mem_Icc.1 hx).1)

/-- In its own direction the map of one direction is the map. -/
theorem sliceMap_self_val {a b : SimplexCategory} (i : Fin N) (k : Fin N → SimplexCategory)
    (g : a ⟶ b) (x : Fin (((sliceFunctor i k).obj a i).len + 1))
    (y : Fin (a.len + 1)) (hxy : x.val = y.val) :
    ((sliceMap i k g i).toOrderHom x).val = (g.toOrderHom y).val := by
  have key : ∀ F : SimplexCategory ⥤ SimplexCategory, F = 𝟭 _ →
      ∀ x : Fin ((F.obj a).len + 1), x.val = y.val →
        ((F.map g).toOrderHom x).val = (g.toOrderHom y).val := by
    rintro F rfl x hx
    obtain rfl : x = y := Fin.ext hx
    rfl
  exact key _ (if_pos rfl) x hxy

/-- In the other directions the map of one direction is bijective. -/
theorem sliceMap_bijective {a b : SimplexCategory} {i j : Fin N} (hj : j ≠ i)
    (k : Fin N → SimplexCategory) (g : a ⟶ b) :
    Function.Bijective (sliceMap i k g j).toOrderHom := by
  have key : ∀ F : SimplexCategory ⥤ SimplexCategory, F = (Functor.const _).obj (k j) →
      Function.Bijective (F.map g).toOrderHom := by
    rintro F rfl
    exact Function.bijective_id
  exact key _ (if_neg hj)

/-- The length in its own direction of a slice index. -/
theorem len_sliceFunctor_self (i : Fin N) (k : Fin N → SimplexCategory) (a : SimplexCategory) :
    ((sliceFunctor i k).obj a i).len = a.len := by
  have key : ∀ F : SimplexCategory ⥤ SimplexCategory, F = 𝟭 _ → (F.obj a).len = a.len := by
    rintro F rfl
    rfl
  exact key _ (if_pos rfl)

/-- An injective map gives injective maps of one direction. -/
theorem sliceMap_injective {a b : SimplexCategory} (i : Fin N) (k : Fin N → SimplexCategory)
    {g : a ⟶ b} (hg : Function.Injective g.toOrderHom) (j : Fin N) :
    Function.Injective (sliceMap i k g j).toOrderHom := by
  by_cases hj : j = i
  · subst hj
    intro x x' e
    refine Fin.ext ?_
    have hlen := len_sliceFunctor_self j k a
    have h := sliceMap_self_val j k g x (Fin.cast (congrArg (· + 1) hlen) x) rfl
    have h' := sliceMap_self_val j k g x' (Fin.cast (congrArg (· + 1) hlen) x') rfl
    rw [e, h'] at h
    exact (congrArg Fin.val (hg (Fin.ext h.symm)) :)
  · exact (sliceMap_bijective hj k g).1

/-- An injective map as an embedding of the vertices of slice indices. -/
def sliceVertices {a b : SimplexCategory} (i : Fin N) (k : Fin N → SimplexCategory) (g : a ⟶ b)
    (hg : Function.Injective g.toOrderHom) (j : Fin N) :
    Fin (((sliceFunctor i k).obj a j).len + 1) ↪o Fin (((sliceFunctor i k).obj b j).len + 1) :=
  OrderEmbedding.ofStrictMono (sliceMap i k g j).toOrderHom
    ((sliceMap i k g j).toOrderHom.monotone.strictMono_of_injective (sliceMap_injective i k hg j))

/-- The image of the face of everything along the map of one direction. -/
theorem mem_embFace_sliceVertices {a b : SimplexCategory} (i : Fin N)
    (k : Fin N → SimplexCategory) (g : a ⟶ b) (hg : Function.Injective g.toOrderHom)
    {G : Face r ((sliceFunctor i k).obj b)} :
    G ≤ embFace (sliceVertices i k g hg) (Function.Embedding.refl (Fin r))
        (topFace r ((sliceFunctor i k).obj a)) ↔
      ∀ x ∈ G.1 i, ∃ y, (g.toOrderHom y).val = x.val := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Prod.le_def.2 ⟨fun j x hx ↦ ?_, fun β _ ↦
    Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 (h.1 i hx)
    exact ⟨_, (sliceMap_self_val i k g y
      (Fin.cast (congrArg (· + 1) (len_sliceFunctor_self i k a)) y) rfl).symm⟩
  · refine Finset.mem_map.2 ?_
    by_cases hj : j = i
    · subst hj
      obtain ⟨y, hy⟩ := h x hx
      exact ⟨Fin.cast (congrArg (· + 1) (len_sliceFunctor_self j k a)).symm y, Finset.mem_univ _,
        Fin.ext ((sliceMap_self_val j k g _ y rfl).trans hy)⟩
    · obtain ⟨y, hy⟩ := (sliceMap_bijective hj k g).2 x
      exact ⟨y, Finset.mem_univ _, hy⟩

/-- Precomposition with the inverse of an isomorphism is a weak equivalence. -/
theorem isWeakEquivalence_precomp_inv {X Y Z : Diagram N} (f : X ⟶ Y) [IsIso f] :
    HigherCat.IsWeakEquivalence (Canon.mapSpace.precomp (inv f) Z) :=
  have : IsIso (Canon.mapSpace.precomp (inv f) Z) :=
    ⟨Canon.mapSpace.precomp f Z,
      by rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id],
      by rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id]⟩
  isWeakEquivalence_of_isIso _

/-- The vertices of the lower interval. -/
theorem exists_subinterval_zero_val_iff (m n x : ℕ) :
    (∃ y, ((SimplexCategory.subinterval (n := m + n) 0 m (by omega)).toOrderHom y).val = x) ↔
      x ≤ m :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ (Fin.is_le y : _), fun h ↦ ⟨⟨x, Nat.lt_succ_of_le h⟩, rfl⟩⟩

/-- The vertices of the upper interval. -/
theorem exists_subinterval_self_val_iff {m n x : ℕ} (hx : x ≤ m + n) :
    (∃ y, ((SimplexCategory.subinterval (n := m + n) m n le_rfl).toOrderHom y).val = x) ↔ m ≤ x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ Nat.le_add_left m y.val,
    fun h ↦ ⟨⟨x - m, show x - m < n + 1 by omega⟩, Nat.sub_add_cancel h⟩⟩

/-- The first vertex of the upper interval is the last vertex of the lower one. -/
theorem vertexIndex_common_end (r : ℕ) (i : Fin N) (k : Fin N → SimplexCategory) (m n : ℕ) :
    corepMap (vertexIndex r (sliceMap i k
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))) ≫
      corepMap (vertexIndex r (sliceMap i k
        (SimplexCategory.subinterval (n := m + n) 0 m (by omega)))) =
    corepMap (vertexIndex r (sliceMap i k (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))) ≫
      corepMap (vertexIndex r (sliceMap i k
        (SimplexCategory.subinterval (n := m + n) m n le_rfl))) := by
  rw [corepMap_comp, corepMap_comp, vertexIndex_comp, vertexIndex_comp]
  refine congrArg (fun g ↦ corepMap (vertexIndex r g)) ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Fin.ext ?_)))
  exact (Nat.zero_add m).symm

/-- Two intervals with a common end are local in the slice index of the interval which they
cover. -/
theorem isLocal_twoIntervals_slice (r : ℕ) (i : Fin N) (k : Fin N → SimplexCategory) (m n : ℕ) :
    IsLocal (part (twoIntervals r ((sliceFunctor i k).obj ⦋m + n⦌) i m)).ι := by
  let gA := SimplexCategory.subinterval (n := m + n) 0 m (by omega)
  let gB := SimplexCategory.subinterval (n := m + n) m n le_rfl
  let cA := SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)
  let cB := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
  have hgA : Function.Injective gA.toOrderHom := fun x y e ↦
    Fin.ext (Nat.add_right_cancel (congrArg Fin.val e :))
  have hgB : Function.Injective gB.toOrderHom := fun x y e ↦
    Fin.ext (Nat.add_right_cancel (congrArg Fin.val e :))
  have hcA : Function.Injective cA.toOrderHom :=
    fun x y _ ↦ Subsingleton.elim (α := Fin 1) x y
  let vA := sliceVertices i k gA hgA
  let vB := sliceVertices i k gB hgB
  let i₀ := sliceVertices i k cA hcA
  let id' := Function.Embedding.refl (Fin r)
  have hle : ∀ x : Fin (((sliceFunctor i k).obj ⦋m + n⦌ i).len + 1), x.val ≤ m + n := fun x ↦
    (Fin.is_le x).trans (len_sliceFunctor_self i k _).le
  let upper : LowerSet (Face r ((sliceFunctor i k).obj ⦋m + n⦌)) :=
    ⟨{G | ∀ a ∈ G.1 i, m ≤ a.val}, fun _ _ hle h a ha ↦ h a (hle.1 i ha)⟩
  have hupper : upper ≤ twoIntervals r _ i m := fun _ h ↦ Or.inr h
  let φ := faceMap vA id'
  let V := part upper
  let W := part (twoIntervals r ((sliceFunctor i k).obj ⦋m + n⦌) i m)
  let j := Sub.lift (faceMap vB id') V fun {d _} z ↦
    (congrArg (· ∈ upper) (face_faceHom_comp (d := d) vB id' z)).mpr fun a ha ↦
      (exists_subinterval_self_val_iff (hle a)).1 ((mem_embFace_sliceVertices i k gB hgB).1
        (embFace_mono vB id' (le_topFace _)) a ha)
  have : IsIso j := Sub.isIso_lift _ _ _
    (fun {d _} _ _ e ↦ faceHom_comp_injective (d := d) vB id' e) fun {d _} z hz ↦
    exists_faceHom_comp (d := d) vB id'
      ((mem_embFace_sliceVertices i k gB hgB).2 fun a ha ↦ (exists_subinterval_self_val_iff (hle a)).2 (hz a ha))
  let i' := Sub.lift (faceMap i₀ id') (Sub.preimage φ V) fun {d _} z ↦ by
    refine (congrArg (· ∈ upper) (face_faceHom_comp (d := d) vA id' _)).mpr ?_
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    rw [show (face (d := d) ((faceMap i₀ id').app d |>.app _ z)).1 = _ from
      congrArg Prod.fst (face_faceHom_comp (d := d) i₀ id' z)] at hb
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hb
    change m ≤ ((sliceMap i k gA i).toOrderHom ((sliceMap i k cA i).toOrderHom y)).val
    rw [sliceMap_self_val i k gA _ (Fin.last m)
      (sliceMap_self_val i k cA y (0 : Fin 1) (by
        have := y.isLt
        have := len_sliceFunctor_self i k ⦋0⦌
        change _ = 0 at this
        simp only [Fin.val_zero]
        omega))]
    exact le_rfl
  have : IsIso i' := Sub.isIso_lift _ _ _
    (fun {d _} _ _ e ↦ faceHom_comp_injective (d := d) i₀ id' e) fun {d _} z hz ↦
    exists_faceHom_comp (d := d) i₀ id' ((mem_embFace_sliceVertices i k cA hcA).2 fun a ha ↦
      ⟨0, by
        have h := (show upper.carrier _ from (congrArg (· ∈ upper)
          (face_faceHom_comp (d := d) vA id' z)).mp hz) _ (Finset.mem_map_of_mem _ ha)
        change m ≤ ((sliceMap i k gA i).toOrderHom a).val at h
        have ha' := len_sliceFunctor_self i k ⦋m⦌
        rw [sliceMap_self_val i k gA a (Fin.cast (congrArg (· + 1) ha') a) rfl] at h
        change m = a.val
        have h' : m ≤ a.val + 0 := h
        have := a.isLt
        change _ = m at ha'
        omega⟩)
  have hφ : ∀ {d : Index N} {l}
      (z : ((corep (Index.mk r ((sliceFunctor i k).obj ⦋m⦌))).obj d).obj l),
      W.Mem ((φ.app d).app l z) := fun {d _} z ↦
    (congrArg (· ∈ twoIntervals r _ i m) (face_faceHom_comp (d := d) vA id' z)).mpr
      (Or.inl fun a ha ↦ (exists_subinterval_zero_val_iff m n _).1 ((mem_embFace_sliceVertices i k gA hgA).1
        (embFace_mono vA id' (le_topFace _)) a ha))
  have sq := Sub.isPushout_attach φ (part_mono hupper) hφ
    (fun {d _} z hz ↦ hz.symm.imp id fun h ↦ exists_faceHom_comp (d := d) vA id'
      ((mem_embFace_sliceVertices i k gA hgA).2 fun a ha ↦ (exists_subinterval_zero_val_iff m n _).2 (h a ha)))
    (fun {d _} _ _ _ _ e ↦ faceHom_comp_injective (d := d) vA id' e)
  have eA : faceHom vA id' = vertexIndex r (sliceMap i k gA) :=
    faceHom_refl vA _ fun _ _ ↦ rfl
  have eB : faceHom vB id' = vertexIndex r (sliceMap i k gB) :=
    faceHom_refl vB _ fun _ _ ↦ rfl
  have e₀ : faceHom i₀ id' = vertexIndex r (sliceMap i k cA) :=
    faceHom_refl i₀ _ fun _ _ ↦ rfl
  refine isLocal_of_isHomotopyPullback sq _ fun C hC ↦ ?_
  let Z := model C
  let lm := levelMap C
  have hlm (d : Index N) : HigherCat.IsWeakEquivalence (lm d) :=
    (Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_levelMap C d)
  have hcomm {d d' : Index N} (u : d ⟶ d') :
      lm d ≫ Canon.mapSpace.precomp (corepMap u) Z = (Functor.uncurry.obj C).map u ≫ lm d' :=
    levelMap_naturality u
  have hj : inv j ≫ faceMap vB id' = V.ι := by rw [IsIso.inv_comp_eq]; rfl
  have hi : inv i' ≫ faceMap i₀ id' = (Sub.preimage φ V).ι := by rw [IsIso.inv_comp_eq]; rfl
  have ha : Sub.lift ((Sub.preimage φ V).ι ≫ φ) V (fun z ↦ z.2) =
      inv i' ≫ corepMap (vertexIndex r (sliceMap i k cB)) ≫ j := by
    rw [← cancel_mono V.ι]
    refine (Sub.lift_ι _ _ _).trans ?_
    rw [Category.assoc, Category.assoc,
      show j ≫ V.ι = faceMap vB id' from rfl, ← hi, Category.assoc]
    refine congrArg (inv i' ≫ ·) ?_
    change corepMap (faceHom i₀ id') ≫ corepMap (faceHom vA id') =
      corepMap (vertexIndex r (sliceMap i k cB)) ≫ corepMap (faceHom vB id')
    rw [eA, eB, e₀]
    exact vertexIndex_common_end r i k m n
  refine (isHomotopyPullback_iff_of_isWeakEquivalence
    (ω := lm (Index.mk r ((sliceFunctor i k).obj ⦋m + n⦌)))
    (α := lm (Index.mk r ((sliceFunctor i k).obj ⦋m⦌)))
    (β := lm (Index.mk r ((sliceFunctor i k).obj ⦋n⦌)) ≫ Canon.mapSpace.precomp (inv j) Z)
    (γ := lm (Index.mk r ((sliceFunctor i k).obj ⦋0⦌)) ≫ Canon.mapSpace.precomp (inv i') Z)
    (hlm _) (hlm _) ((hlm _).comp (isWeakEquivalence_precomp_inv j))
    ((hlm _).comp (isWeakEquivalence_precomp_inv i')) ?_ ?_ ?_ ?_
    (isHomotopyPullback_levels hC r i k m n).w ?_).1 (isHomotopyPullback_levels hC r i k m n)
  · rw [Sub.lift_ι, show φ = corepMap (vertexIndex r (sliceMap i k gA)) from congrArg corepMap eA]
    exact (hcomm _).symm
  · rw [Sub.homOfLE_ι, ← hj, show faceMap vB id' = corepMap (vertexIndex r (sliceMap i k gB)) from
      congrArg corepMap eB, Canon.mapSpace.precomp_comp, ← Category.assoc, ← Category.assoc,
      hcomm]
  · rw [← hi, show faceMap i₀ id' = corepMap (vertexIndex r (sliceMap i k cA)) from
      congrArg corepMap e₀,
      Canon.mapSpace.precomp_comp, ← Category.assoc, ← Category.assoc, hcomm]
  · rw [ha, Canon.mapSpace.precomp_comp,
      Canon.mapSpace.precomp_comp (corepMap (vertexIndex r (sliceMap i k cB))) j]
    simp only [Category.assoc]
    rw [← Category.assoc (Canon.mapSpace.precomp (inv j) Z) (Canon.mapSpace.precomp j (model C)),
      ← Canon.mapSpace.precomp_comp j (inv j), IsIso.hom_inv_id, Canon.mapSpace.precomp_id,
      Category.id_comp, ← Category.assoc (lm _), hcomm, Category.assoc]
  · rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp,
      ← Category.assoc, ← sq.w, Category.assoc]

/-- An index is its slice at its own length in a direction. -/
theorem sliceFunctor_obj_len (i : Fin N) (k : Fin N → SimplexCategory) :
    (sliceFunctor i k).obj ⦋(k i).len⦌ = k := funext fun j ↦ by
  have key : ∀ F : SimplexCategory ⥤ SimplexCategory,
      F = (if j = i then 𝟭 _ else (Functor.const _).obj (k j)) → F.obj ⦋(k i).len⦌ = k j := by
    rintro F rfl
    split_ifs with h
    · subst h
      rfl
    · rfl
  exact key _ rfl

/-- Two intervals with a common end in one direction are local. -/
theorem isLocal_twoIntervals (r : ℕ) (k : Fin N → SimplexCategory) (i : Fin N) {c : ℕ}
    (hc : c ≤ (k i).len) : IsLocal (part (twoIntervals r k i c)).ι := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hc
  have key : ∀ k' : Fin N → SimplexCategory, (sliceFunctor i k).obj ⦋c + n⦌ = k' →
      IsLocal (part (twoIntervals r k' i c)).ι := by
    rintro k' rfl
    exact isLocal_twoIntervals_slice r i k c n
  exact key k (hn ▸ sliceFunctor_obj_len i k)

/-! ### Convex sets containing the short faces -/

/-- The short faces form a convex set. -/
theorem isConvex_short (r : ℕ) (k : Fin N → SimplexCategory) : IsConvex (short r k) := by
  intro G hG a b ha hb
  refine ⟨hG.1, fun i x hx y hy ↦ ?_⟩
  have := hG.2 i _ (ha i) _ (hb i)
  have hx' : (a i).val ≤ x.val := (Finset.mem_Icc.1 hx).1
  have hy' : y.val ≤ (b i).val := (Finset.mem_Icc.1 hy).2
  omega

/-- The faces missing an end or a label form a convex set. -/
theorem isConvex_hullBoundary (r : ℕ) (k : Fin N → SimplexCategory) :
    IsConvex (hullBoundary r k) := by
  intro G hG a b ha hb e
  refine hG ⟨fun i ↦ ⟨?_, ?_⟩, e.2⟩
  · exact le_antisymm (Finset.mem_Icc.1 (e.1 i).1).1 (Fin.zero_le _) ▸ ha i
  · exact le_antisymm (Fin.le_last _) (Finset.mem_Icc.1 (e.1 i).2).2 ▸ hb i

/-- A box with at most one label which is not short is long in some direction. -/
theorem exists_two_le_len_faceIndex {G : Face r k} (hG : IsBox G) (h : G ∉ short r k)
    (hcard : G.2.card ≤ 1) : ∃ i, 2 ≤ (faceIndex G i).len := by
  have h' : ∃ i, ∃ a ∈ G.1 i, ∃ b ∈ G.1 i, a.val + 1 < b.val := by
    by_contra h'
    push Not at h'
    exact h ⟨hcard, h'⟩
  obtain ⟨i, a, ha, b, hb, hab⟩ := h'
  have := Finset.card_le_card (hG i a ha b hb)
  rw [Fin.card_Icc] at this
  exact ⟨i, show 2 ≤ (G.1 i).card - 1 by omega⟩

/-- For `p ≠ 1` the faces missing an end or a label are local. -/
theorem isLocal_hullBoundary_of_ne_one (hp : p ≠ 1) (q : Fin N → SimplexCategory) :
    IsLocal (part (hullBoundary p q)).ι := by
  have hle : hullBoundary p q ≤ boundary p q := fun G (hG : ¬_) e ↦
    hG (by rw [e]; exact ⟨fun i ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
  refine Sub.isLocal_ι_of_le _ (isLocal_part_of_boundary hle fun G _ hG _ ↦ isLocal_boundary ?_ _)
    (isLocal_boundary hp q)
  rw [(not_not.1 (hG : ¬¬_)).2]
  simpa using hp

/-- A face below the lower or the upper part at `1` of a direction of length at least two misses
a vertex there. -/
theorem exists_notMem_of_mem_twoIntervals {G : Face r k} {i : Fin N} (hi : 2 ≤ (k i).len)
    (hG : G ∈ twoIntervals r k i 1) : ∃ x, x ∉ G.1 i := by
  rcases hG with h | h
  · exact ⟨Fin.last _, fun hx ↦ absurd (h _ hx) (not_le.2 hi)⟩
  · exact ⟨0, fun hx ↦ absurd (h _ hx) (Nat.not_succ_le_zero 0)⟩

/-- The faces missing an end or a label are local, except with one label in an index with all
lengths at most one. -/
theorem isLocal_hullBoundary (h : p = 1 → ∃ i, 2 ≤ (q i).len) :
    IsLocal (part (hullBoundary p q)).ι := by
  generalize hM : size q = M
  induction M using Nat.strong_induction_on generalizing p q with
  | _ M ih =>
    by_cases hp : p = 1
    · subst hp
      obtain ⟨i, hi⟩ := h rfl
      subst hM
      have step : ∀ {t : LowerSet (Face 1 q)} (ht : short 1 q ≤ t), IsConvex t →
          (∀ G ∈ t, G.2.card = 1 → ∃ j, ∃ x, x ∉ G.1 j) →
          IsLocal (Sub.homOfLE (part_mono ht)) := fun ht htc hsmall ↦
        isLocal_part_of_hullBoundary ht (isConvex_short 1 q) htc fun G hG hGs hne hbox ↦ by
          by_cases h1 : G.2.card = 1
          · obtain ⟨j, x, hx⟩ := hsmall G hG h1
            exact ih _ (size_faceIndex_lt (hne j) hx)
              (fun _ ↦ exists_two_le_len_faceIndex hbox hGs h1.le) rfl
          · exact isLocal_hullBoundary_of_ne_one h1 _
      have hshort : IsLocal (part (short 1 q)).ι := by
        have hle : short 1 q ≤ twoIntervals 1 q i 1 := fun G hG ↦ by
          by_contra hc
          obtain ⟨h₁, h₂⟩ := not_or.1 hc
          push Not at h₁ h₂
          obtain ⟨a, ha, ha'⟩ := h₁
          obtain ⟨b, hb, hb'⟩ := h₂
          have := hG.2 i b hb a ha
          omega
        exact Sub.isLocal_ι_of_le _ (step hle (isConvex_twoIntervals 1 q i 1) fun G hG _ ↦
          ⟨i, exists_notMem_of_mem_twoIntervals hi hG⟩) (isLocal_twoIntervals 1 q i (by omega))
      have hle : short 1 q ≤ hullBoundary 1 q := fun G hG e ↦ by
        have := hG.2 i _ (e.1 i).1 _ (e.1 i).2
        simp only [Fin.val_last, Fin.val_zero] at *
        omega
      refine (step hle (isConvex_hullBoundary 1 q) fun G hG h1 ↦ ?_).of_comp_left
        (by rw [Sub.homOfLE_ι]; exact hshort)
      by_contra hc
      push Not at hc
      exact hG ⟨fun j ↦ ⟨hc j _, hc j _⟩,
        Finset.eq_univ_of_card _ (h1.trans (Fintype.card_fin 1).symm)⟩
    · exact isLocal_hullBoundary_of_ne_one hp q

/-- A convex set of faces containing the short ones is local. -/
theorem isLocal_part_of_short {s : LowerSet (Face r k)} (hs : IsConvex s) (h : short r k ≤ s) :
    IsLocal (part s).ι := by
  have key : ∀ {t : LowerSet (Face r k)} (ht : short r k ≤ t), IsConvex t →
      IsLocal (Sub.homOfLE (part_mono ht)) := fun ht htc ↦
    isLocal_part_of_hullBoundary ht (isConvex_short r k) htc fun G _ hG _ hbox ↦
      isLocal_hullBoundary fun hcard ↦ exists_two_le_len_faceIndex hbox hG hcard.le
  have hthin : IsLocal (part (short r k)).ι :=
    Sub.isLocal_ι_of_le _ (key (t := thin r k) (fun _ hG ↦ hG.1) fun _ hG _ _ _ _ ↦ hG)
      (isLocal_thin r k)
  exact (key h hs).of_comp_left (by rw [Sub.homOfLE_ι]; exact hthin)

/-- A subdiagram which depends monotonically on the spans and the labels and contains the maps
with one label in one unit cell is local. -/
theorem isLocal_of_slabs (U : Sub (corep (Index.mk r k)))
    (hU : ∀ {d d' : Index N} {l l' : SimplexCategoryᵒᵖ} (f : Index.mk r k ⟶ d)
      (g : Index.mk r k ⟶ d'), labels f ⊆ labels g →
        (∀ i, vertexMap g i 0 ≤ vertexMap f i 0) →
        (∀ i, vertexMap f i (Fin.last _) ≤ vertexMap g i (Fin.last _)) →
          U.Mem (l := l') (show ((corep (Index.mk r k)).obj d').obj l' from g) →
            U.Mem (l := l) (show ((corep (Index.mk r k)).obj d).obj l from f))
    (hshort : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (f : Index.mk r k ⟶ d),
      (labels f).card ≤ 1 →
      (∀ i, (vertexMap f i (Fin.last _)).val ≤ (vertexMap f i 0).val + 1) →
        U.Mem (l := l) (show ((corep (Index.mk r k)).obj d).obj l from f)) :
    IsLocal U.ι := by
  let s : LowerSet (Face r k) :=
    ⟨{G | ∃ (d : Index N) (f : Index.mk r k ⟶ d),
        U.Mem (l := op ⦋0⦌) (show ((corep (Index.mk r k)).obj d).obj _ from f) ∧
          G.2 ⊆ labels f ∧ ∀ i, ∀ a ∈ G.1 i,
            vertexMap f i 0 ≤ a ∧ a ≤ vertexMap f i (Fin.last _)},
      fun _ _ hle ⟨d, f, hf, hL, hV⟩ ↦
        ⟨d, f, hf, hle.2.trans hL, fun i a ha ↦ hV i a (hle.1 i ha)⟩⟩
  have e : part s = U := Sub.ext fun {d l} z ↦ by
    refine ⟨fun ⟨d', g, hg, hL, hV⟩ ↦ hU (d := d) (d' := d') z g hL
      (fun i ↦ (hV i _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))).1)
      (fun i ↦ (hV i _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))).2) hg, fun hz ↦
      ⟨d, z, hU (d := d) (d' := d) z z subset_rfl (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hz,
        subset_rfl, fun i a ha ↦ ?_⟩⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨(vertexMap _ i).monotone (Fin.zero_le x), (vertexMap _ i).monotone (Fin.le_last x)⟩
  refine e ▸ isLocal_part_of_short (s := s) (fun G ⟨d, f, hf, hL, hV⟩ a b ha hb ↦
    ⟨d, f, hf, hL, fun i x hx ↦ ⟨(hV i _ (ha i)).1.trans (Finset.mem_Icc.1 hx).1,
      (Finset.mem_Icc.1 hx).2.trans (hV i _ (hb i)).2⟩⟩) fun G hG ↦ ?_
  obtain ⟨G', hle, hne, hG'⟩ :
      ∃ G', G ≤ G' ∧ (∀ i, (G'.1 i).Nonempty) ∧ G' ∈ short r k := by
    classical
    refine ⟨(fun i ↦ if (G.1 i).Nonempty then G.1 i else {0}, G.2),
      Prod.le_def.2 ⟨fun i ↦ ?_, le_rfl⟩, fun i ↦ ?_, hG.1, fun i a ha b hb ↦ ?_⟩
    · change G.1 i ⊆ ite _ _ _
      split_ifs with h
      · exact subset_rfl
      · rw [Finset.not_nonempty_iff_eq_empty.1 h]
        exact Finset.empty_subset _
    · change (ite _ _ _ : Finset _).Nonempty
      split_ifs with h
      exacts [h, ⟨0, Finset.mem_singleton_self 0⟩]
    · change a ∈ ite _ _ _ at ha
      change b ∈ ite _ _ _ at hb
      split_ifs at ha hb
      · exact hG.2 i a ha b hb
      · rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
        omega
  let f := faceHom (faceVertices G' hne) (faceLabels G') ≫ 𝟙 _
  have hf : face f = G' := by
    rw [face_faceHom_comp, show face (𝟙 (Index.mk G'.2.card (faceIndex G'))) =
      topFace _ _ from Prod.ext (funext fun _ ↦ Finset.image_id)
        (Finset.eq_univ_of_forall fun β ↦ mem_labels.2 (Fin.succ_ne_zero β)),
      embFace_faceVertices]
  have hend : ∀ i x, vertexMap f i x ∈ G'.1 i := fun i x ↦
    (congrFun (congrArg Prod.fst hf) i).subset (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  refine s.lower hle ⟨_, f,
    hshort f ?_ (fun i ↦ hG'.2 i _ (hend i 0) _ (hend i _)), ?_, fun i a ha ↦ ?_⟩
  · exact (congrArg (fun G : Face r k ↦ G.2.card) hf).trans_le hG'.1
  · exact (congrArg Prod.snd hf).ge
  · rw [← hf] at ha
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨(vertexMap _ i).monotone (Fin.zero_le x), (vertexMap _ i).monotone (Fin.le_last x)⟩

end CobordismLow.Local
