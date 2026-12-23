import Canon.CobordismLow.Structured.Proofs.Assembly.Glue

/-!
# Locality of a map on the union of two subdiagrams

The union of two subdiagrams is their pushout along the intersection.  So a map of diagrams which
is local from two subdiagrams to two others, and from intersection to intersection, is local from
union to union.

## Main definitions

* `CobordismLow.Local.Sub.restrictMap`: a map of diagrams between subdiagrams.

## Main results

* `CobordismLow.Local.Sub.isPushout_restrictMap`, `isPushout_of_le_union`, `isPushout_union`:
  pushout squares of subdiagrams covered by two others.
* `CobordismLow.Local.Sub.isLocal_restrictMap_union`: locality on a union.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace CobordismLow.Local.Sub

variable {N : ℕ} {F G : Diagram N}

/-- The first subdiagram lies in the union. -/
theorem le_union_left (s t : Sub F) : s ≤ union s t := fun _ _ _ h ↦ Or.inl h

/-- The second subdiagram lies in the union. -/
theorem le_union_right (s t : Sub F) : t ≤ union s t := fun _ _ _ h ↦ Or.inr h

/-- A map sends the first subdiagram into the second. -/
def MapsInto (φ : F ⟶ G) (a : Sub F) (b : Sub G) : Prop :=
  ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l), a.Mem z →
    b.Mem ((φ.app d).app l z)

/-- A map of diagrams between subdiagrams. -/
def restrictMap (φ : F ⟶ G) (a : Sub F) (b : Sub G) (h : MapsInto φ a b) :
    a.toDiagram ⟶ b.toDiagram :=
  lift (a.ι ≫ φ) b fun z ↦ h z.1 z.2

/-- Restrictions of a map commute with inclusions. -/
theorem homOfLE_restrictMap (φ : F ⟶ G) {a a' : Sub F} {b b' : Sub G} (h : MapsInto φ a b)
    (h' : MapsInto φ a' b') (ha : a ≤ a') (hb : b ≤ b') :
    homOfLE ha ≫ restrictMap φ a' b' h' = restrictMap φ a b h ≫ homOfLE hb :=
  rfl

/-- A map sends a subdiagram into another when the first lies in the preimage of the second. -/
theorem mapsInto_of_le {φ : F ⟶ G} {a : Sub F} {b : Sub G} (h : a ≤ preimage φ b) :
    MapsInto φ a b :=
  fun z hz ↦ h z hz

/-- A subdiagram covered by a smaller one and the image of a subdiagram of another diagram under
an injective map is glued from them along their common part. -/
theorem isPushout_restrictMap (φ : F ⟶ G)
    (hinj : ∀ (d : Index N) (l : SimplexCategoryᵒᵖ), Function.Injective ((φ.app d).app l))
    {r t : Sub F} {s w : Sub G} (hrt : r ≤ t) (hsw : s ≤ w) (hrs : MapsInto φ r s)
    (htw : MapsInto φ t w) (hr : inter t (preimage φ s) ≤ r)
    (hw : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : (G.obj d).obj l), w.Mem z →
      s.Mem z ∨ ∃ y, t.Mem y ∧ (φ.app d).app l y = z) :
    IsPushout (restrictMap φ r s hrs) (homOfLE hrt) (homOfLE hsw) (restrictMap φ t w htw) := by
  refine isPushout_of_app rfl fun d l ↦ ?_
  have : Mono (((homOfLE hsw).app d).app l) := (mono_iff_injective _).2 fun x y e ↦
    Subtype.ext (congrArg Subtype.val e :)
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun y y' _ _ e ↦ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun x x' e ↦ Subtype.ext
      (congrArg Subtype.val e.2 :), fun x y e ↦ ?_⟩
    have exy : x.1 = (φ.app d).app l y.1 := congrArg Subtype.val e
    refine ⟨⟨y.1, hr y.1 ⟨y.2, show s.Mem _ from ?_⟩⟩, Subtype.ext exy.symm, rfl⟩
    rw [← exy]
    exact x.2
  · refine Set.eq_univ_of_forall fun z ↦ ?_
    rcases hw z.1 z.2 with h | ⟨y, hy, e⟩
    · exact Or.inl ⟨⟨z.1, h⟩, rfl⟩
    · exact Or.inr ⟨⟨y, hy⟩, Subtype.ext e⟩
  · exact Subtype.ext (hinj d l (congrArg Subtype.val e :))

/-- A subdiagram with exactly the simplices of two others is glued from them along the one of
their common simplices. -/
theorem isPushout_of_le_union {r s t w : Sub F} (hrs : r ≤ s) (hrt : r ≤ t) (hsw : s ≤ w)
    (htw : t ≤ w) (hr : inter s t ≤ r) (hw : w ≤ union s t) :
    IsPushout (homOfLE hrs) (homOfLE hrt) (homOfLE hsw) (homOfLE htw) :=
  isPushout_restrictMap (𝟙 F) (fun _ _ ↦ Function.injective_id) hrt hsw
    (mapsInto_of_le hrs) (mapsInto_of_le htw) (fun _ _ z hz ↦ hr z ⟨hz.2, hz.1⟩)
    fun z hz ↦ (hw z hz).imp id fun h ↦ ⟨z, h, rfl⟩

/-- The union of two subdiagrams is their pushout along the intersection. -/
theorem isPushout_union (s t : Sub F) :
    IsPushout (homOfLE (inter_le_left s t)) (homOfLE (inter_le_right s t))
      (homOfLE (le_union_left s t)) (homOfLE (le_union_right s t)) :=
  isPushout_of_le_union _ _ _ _ le_rfl le_rfl

/-- A map which is local on two subdiagrams and on their intersection is local on the union. -/
theorem isLocal_restrictMap_union (φ : F ⟶ G) {s t : Sub F} {s' t' : Sub G}
    (hs : MapsInto φ s s') (ht : MapsInto φ t t')
    (h₁ : IsLocal (restrictMap φ s s' hs)) (h₂ : IsLocal (restrictMap φ t t' ht))
    (h₃ : IsLocal (restrictMap φ (inter s t) (inter s' t') fun z h ↦ ⟨hs z h.1, ht z h.2⟩)) :
    IsLocal (restrictMap φ (union s t) (union s' t')
      fun z h ↦ h.imp (hs z) (ht z)) :=
  IsLocal.pushout_map (isPushout_union s t) (isPushout_union s' t') rfl rfl rfl rfl h₃ h₁ h₂

/-- A map which is local into a larger subdiagram after a local inclusion of the image side. -/
theorem isLocal_restrictMap_of_homOfLE (φ : F ⟶ G) {a a' : Sub F} {b b' : Sub G} (ha : a ≤ a')
    (hb : b ≤ b') (h : MapsInto φ a b) (h' : MapsInto φ a' b') (hla : IsLocal (homOfLE ha))
    (hlb : IsLocal (homOfLE hb)) (hl : IsLocal (restrictMap φ a b h)) :
    IsLocal (restrictMap φ a' b' h') :=
  IsLocal.of_square (homOfLE_restrictMap φ h h' ha hb).symm hla hlb hl

end CobordismLow.Local.Sub
