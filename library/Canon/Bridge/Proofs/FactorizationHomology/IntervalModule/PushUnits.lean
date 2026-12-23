/-
The morphisms that add an empty disc beside a surface with a disc and the paths between their
composites with attachments.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PushPaths

/-!
# Paths of attachments of a disc and an empty disc

* `unitFirstHom`, `unitSecondHom`: an empty disc added before or after the disc of a surface.
* `halfBesideHom`, `shrinkBesideHom`: the disc shrunk to a half, or the surface squeezed, beside
  the other.
* Their composites with attachments push by `PushData 1`.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open IncreasingMap Mfld2Op Surface

namespace PushData

/-- The second of two discs alone. -/
def dropFirst (d : PushData 2) : PushData 1 where
  base := d.base
  fixes := d.fixes
  disc := ![d.disc 1]
  base_lt i x y := by fin_cases i; exact d.base_lt 1 x y
  disc_lt i j h := absurd h (by omega)

/-- The first of two discs alone. -/
def dropSecond (d : PushData 2) : PushData 1 where
  base := d.base
  fixes := d.fixes
  disc := ![d.disc 0]
  base_lt i x y := by fin_cases i; exact d.base_lt 0 x y
  disc_lt i j h := absurd h (by omega)

/-- A plane shrunk towards the half of `a`, attached. -/
def halfMix (a : IncreasingMap) (t : I) : PushData 1 where
  base := squeeze
  fixes := fixesNonpos_squeeze
  disc := ![(mix t IncreasingMap.id a).comp beyond]
  base_lt i x y := by fin_cases i; exact squeeze_lt_beyond _ _
  disc_lt i j h := absurd h (by omega)

/-- A disc attached after squeezing the surface. -/
def squeezeThenAttach (t : I) : PushData 1 where
  base := (mix t IncreasingMap.id squeeze).comp squeeze
  fixes := (fixesNonpos_id.mix fixesNonpos_squeeze t).comp fixesNonpos_squeeze
  disc := ![beyond]
  base_lt i x y := by fin_cases i; exact squeeze_lt_beyond _ _
  disc_lt i j h := absurd h (by omega)

/-- The surface squeezed after attaching a disc. -/
def attachThenSqueeze (t : I) : PushData 1 where
  base := squeeze.comp (mix t IncreasingMap.id squeeze)
  fixes := fixesNonpos_squeeze.comp (fixesNonpos_id.mix fixesNonpos_squeeze t)
  disc := ![beyond.comp (mix t IncreasingMap.id squeeze)]
  base_lt i x y := by
    fin_cases i
    exact (mix t IncreasingMap.id squeeze).strictMono (squeeze_lt_beyond x y)
  disc_lt i j h := absurd h (by omega)

theorem continuous_dropFirst : Continuous dropFirst :=
  continuous_of_apply (φ := dropFirst) (continuous_base_apply (φ := id) continuous_id)
    fun i => by
      fin_cases i
      exact continuous_disc_apply continuous_id 1

theorem continuous_dropSecond : Continuous dropSecond :=
  continuous_of_apply (φ := dropSecond) (continuous_base_apply (φ := id) continuous_id)
    fun i => by
      fin_cases i
      exact continuous_disc_apply continuous_id 0

theorem continuous_halfMix (a : IncreasingMap) : Continuous (halfMix a) :=
  continuous_of_apply (squeeze.contDiff.continuous.comp continuous_snd) fun i => by
    fin_cases i
    exact beyond.contDiff.continuous.comp (continuous_mix _ _)

theorem continuous_squeezeThenAttach : Continuous squeezeThenAttach :=
  continuous_of_apply (squeeze.contDiff.continuous.comp (continuous_mix _ _)) fun i => by
    fin_cases i
    exact beyond.contDiff.continuous.comp continuous_snd

theorem continuous_attachThenSqueeze : Continuous attachThenSqueeze :=
  continuous_of_apply (continuous_precomp (continuous_mix IncreasingMap.id squeeze) squeeze)
    fun i => by
      fin_cases i
      exact continuous_precomp (continuous_mix IncreasingMap.id squeeze) beyond

/-- The path of data of the associativity of an attachment. -/
def attachMixPath : Path (attachMix 0) (attachMix 1) :=
  ⟨⟨attachMix, continuous_attachMix⟩, rfl, rfl⟩

/-- The path of data of multiplying three planes and attaching. -/
def besidePlanesPath : Path (besidePlanes 0) (besidePlanes 1) :=
  ⟨⟨besidePlanes, continuous_besidePlanes⟩, rfl, rfl⟩

/-- The path of data of a plane shrunk to a half. -/
def halfMixPath (a : IncreasingMap) : Path (halfMix a 0) (halfMix a 1) :=
  ⟨⟨halfMix a, continuous_halfMix a⟩, rfl, rfl⟩

/-- The path of data of squeezing and attaching. -/
def squeezeThenAttachPath : Path (squeezeThenAttach 0) (squeezeThenAttach 1) :=
  ⟨⟨squeezeThenAttach, continuous_squeezeThenAttach⟩, rfl, rfl⟩

/-- The path of data of attaching and squeezing. -/
def attachThenSqueezePath : Path (attachThenSqueeze 0) (attachThenSqueeze 1) :=
  ⟨⟨attachThenSqueeze, continuous_attachThenSqueeze⟩, rfl, rfl⟩

/-! ### The common ends -/

theorem splitFirst_attachMix_zero : (attachMix 0).splitFirst = besidePlanes 0 :=
  ext' (mix_zero _ _) (funext fun i => IncreasingMap.ext fun x => by
    fin_cases i <;> simp [splitFirst, attachMix, besidePlanes, assocMap, mix_zero])

theorem besidePlanes_one : besidePlanes 1 = (attachMix 0).splitSecond :=
  ext' (mix_zero _ _).symm (funext fun i => IncreasingMap.ext fun x => by
    fin_cases i <;> simp [splitSecond, attachMix, besidePlanes, assocMap, mix_zero, mix_one])

theorem splitSecond_attachMix_one : (attachMix 1).splitSecond = (attachMix 0).pushFirst :=
  ext' (IncreasingMap.ext fun x => by simp [splitSecond, pushFirst, attachMix])
    (funext fun i => IncreasingMap.ext fun x => by
      fin_cases i <;> simp [splitSecond, pushFirst, attachMix, mix_zero, mix_one])

theorem splitFirst_attachMix_one : (attachMix 1).splitFirst = (attachMix 0).attachAfter :=
  ext' (IncreasingMap.ext fun x => by simp [splitFirst, attachAfter, attachMix])
    (funext fun i => IncreasingMap.ext fun x => by
      fin_cases i <;> simp [splitFirst, attachAfter, attachMix, mix_zero, mix_one])

theorem attachAfter_attachMix_one : (attachMix 1).attachAfter = (attachMix 1).pushFirst :=
  ext' (IncreasingMap.ext fun x => by simp [pushFirst, attachAfter, attachMix])
    (funext fun i => IncreasingMap.ext fun x => by
      fin_cases i <;> simp [pushFirst, attachAfter, attachMix, mix_one])

theorem halfMix_one_exp : halfMix exp 1 = (attachMix 0).dropFirst :=
  ext' (mix_zero _ _).symm (funext fun i => IncreasingMap.ext fun x => by
    fin_cases i; simp [halfMix, dropFirst, attachMix, mix_zero, mix_one])

theorem halfMix_one_negExp : halfMix negExp 1 = (attachMix 0).dropSecond :=
  ext' (mix_zero _ _).symm (funext fun i => IncreasingMap.ext fun x => by
    fin_cases i; simp [halfMix, dropSecond, attachMix, mix_zero, mix_one])

theorem squeezeThenAttach_zero (a : IncreasingMap) : squeezeThenAttach 0 = halfMix a 0 :=
  ext' (IncreasingMap.ext fun x => by simp [squeezeThenAttach, halfMix])
    (funext fun i => IncreasingMap.ext fun x => by
      fin_cases i; simp [squeezeThenAttach, halfMix, mix_zero])

theorem attachThenSqueeze_zero (a : IncreasingMap) : attachThenSqueeze 0 = halfMix a 0 :=
  ext' (IncreasingMap.ext fun x => by simp [attachThenSqueeze, halfMix])
    (funext fun i => IncreasingMap.ext fun x => by
      fin_cases i; simp [attachThenSqueeze, halfMix, mix_zero])

theorem squeezeThenAttach_one : squeezeThenAttach 1 = (attachMix 1).dropFirst :=
  ext' (IncreasingMap.ext fun x => by simp [squeezeThenAttach, dropFirst, attachMix])
    (funext fun i => IncreasingMap.ext fun x => by
      fin_cases i; simp [squeezeThenAttach, dropFirst, attachMix, mix_one])

theorem attachThenSqueeze_one : attachThenSqueeze 1 = (attachMix 1).dropSecond :=
  ext' (IncreasingMap.ext fun x => by simp [attachThenSqueeze, dropSecond, attachMix])
    (funext fun i => IncreasingMap.ext fun x => by
      fin_cases i; simp [attachThenSqueeze, dropSecond, attachMix, mix_one])

end PushData

variable {S : Surface.{u} false}

/-- The components of a morphism that adds an empty disc before the disc. -/
def unitFirstComponent (S : Surface.{u} false) :
    ∀ i : Fin 2, (withDisk S).2 i ⟶ (withTwoDisks S).2 (![0, 2] i)
  | 0 => 𝟙 S
  | 1 => 𝟙 _

theorem unitFirstComponent_ne (S : Surface.{u} false) (i i' : Fin 2) (h : i < i')
    (x : (Surface.forget false).obj ((withDisk S).2 i))
    (x' : (Surface.forget false).obj ((withDisk S).2 i')) :
    (⟨![0, 2] i, (Surface.forget false).map (unitFirstComponent S i) x⟩ :
      Σ j, (Surface.forget false).obj ((withTwoDisks S).2 j)) ≠
        ⟨![0, 2] i', (Surface.forget false).map (unitFirstComponent S i') x'⟩ := by
  obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt h
  exact Fam.sigma_mk_ne_of_fst (by decide : (0 : Fin 3) ≠ 2) _ _

/-- An empty disc added before the disc. -/
def unitFirstHom (S : Surface.{u} false) : withDisk S ⟶ withTwoDisks S :=
  Fam.Hom.ofIndexed ![0, 2] (unitFirstComponent S)
    (fun _ => Surface.injective_forget_false_map _) (unitFirstComponent_ne S)

/-- The components of a morphism that adds an empty disc after the disc. -/
def unitSecondComponent (S : Surface.{u} false) :
    ∀ i : Fin 2, (withDisk S).2 i ⟶ (withTwoDisks S).2 (![0, 1] i)
  | 0 => 𝟙 S
  | 1 => 𝟙 _

theorem unitSecondComponent_ne (S : Surface.{u} false) (i i' : Fin 2) (h : i < i')
    (x : (Surface.forget false).obj ((withDisk S).2 i))
    (x' : (Surface.forget false).obj ((withDisk S).2 i')) :
    (⟨![0, 1] i, (Surface.forget false).map (unitSecondComponent S i) x⟩ :
      Σ j, (Surface.forget false).obj ((withTwoDisks S).2 j)) ≠
        ⟨![0, 1] i', (Surface.forget false).map (unitSecondComponent S i') x'⟩ := by
  obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt h
  exact Fam.sigma_mk_ne_of_fst (by decide : (0 : Fin 3) ≠ 1) _ _

/-- An empty disc added after the disc. -/
def unitSecondHom (S : Surface.{u} false) : withDisk S ⟶ withTwoDisks S :=
  Fam.Hom.ofIndexed ![0, 1] (unitSecondComponent S)
    (fun _ => Surface.injective_forget_false_map _) (unitSecondComponent_ne S)

/-- The components of a surface beside a plane shrunk towards the half of a map. -/
def halfBesideComponent (S : Surface.{u} false) (a : IncreasingMap) (t : I) :
    ∀ i : Fin 2, (withDisk S).2 i ⟶ (withDisk S).2 i
  | 0 => 𝟙 S
  | 1 => planeProd (mix t IncreasingMap.id a) IncreasingMap.id

theorem halfBesideComponent_ne (S : Surface.{u} false) (a : IncreasingMap) (t : I) (i i' : Fin 2)
    (h : i < i') (x : (Surface.forget false).obj ((withDisk S).2 i))
    (x' : (Surface.forget false).obj ((withDisk S).2 i')) :
    (⟨i, (Surface.forget false).map (halfBesideComponent S a t i) x⟩ :
      Σ j, (Surface.forget false).obj ((withDisk S).2 j)) ≠
        ⟨i', (Surface.forget false).map (halfBesideComponent S a t i') x'⟩ :=
  Fam.sigma_mk_ne_of_fst h.ne _ _

/-- A surface beside a plane shrunk towards the half of a map. -/
def halfBesideHom (S : Surface.{u} false) (a : IncreasingMap) (t : I) :
    withDisk S ⟶ withDisk S :=
  Fam.Hom.ofIndexed id (halfBesideComponent S a t)
    (fun _ => Surface.injective_forget_false_map _) (halfBesideComponent_ne S a t)

theorem continuous_halfBesideHom (S : Surface.{u} false) (a : IncreasingMap) :
    Continuous (halfBesideHom S a) := by
  refine Fam.Hom.continuous_ofIndexed (X := withDisk S) (Y := withDisk S) id
    (fun t => halfBesideComponent S a t) _ _ fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact Surface.continuous_planeProd _ _ (continuous_mix _ _) continuous_snd

variable (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)

/-- The components of a squeezed surface beside a plane. -/
def squeezeBesideComponent (t : I) : ∀ i : Fin 2, (withDisk S).2 i ⟶ (withDisk S).2 i
  | 0 => Surface.push c hc (mix t IncreasingMap.id squeeze)
      (fixesNonpos_id.mix fixesNonpos_squeeze t)
  | 1 => 𝟙 _

theorem squeezeBesideComponent_ne (t : I) (i i' : Fin 2) (h : i < i')
    (x : (Surface.forget false).obj ((withDisk S).2 i))
    (x' : (Surface.forget false).obj ((withDisk S).2 i')) :
    (⟨i, (Surface.forget false).map (squeezeBesideComponent c hc t i) x⟩ :
      Σ j, (Surface.forget false).obj ((withDisk S).2 j)) ≠
        ⟨i', (Surface.forget false).map (squeezeBesideComponent c hc t i') x'⟩ :=
  Fam.sigma_mk_ne_of_fst h.ne _ _

/-- A squeezed surface beside a plane. -/
def squeezeBesideHom (t : I) : withDisk S ⟶ withDisk S :=
  Fam.Hom.ofIndexed id (squeezeBesideComponent c hc t)
    (fun _ => Surface.injective_forget_false_map _) (squeezeBesideComponent_ne c hc t)

theorem continuous_squeezeBesideHom : Continuous (squeezeBesideHom c hc) := by
  refine Fam.Hom.continuous_ofIndexed (X := withDisk S) (Y := withDisk S) id
    (fun t => squeezeBesideComponent c hc t) _ _ fun i => ?_
  fin_cases i
  · exact Surface.continuous_push c hc (fun t : I => mix t IncreasingMap.id squeeze)
      (fun t => fixesNonpos_id.mix fixesNonpos_squeeze t) (continuous_mix _ _)
  · exact continuous_const

theorem unitFirstHom_comp_pushHomTwo (d : PushData 2) :
    unitFirstHom S ≫ pushHomTwo c hc d = pushHomOne c hc d.dropFirst :=
  Subtype.ext (funext fun i => congrArg
    (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ : Fam.Component (withDisk S) (single S) i))
    (show unitFirstComponent S i ≫
        pushComponent₃ c hc d.base d.fixes (d.disc 0) (d.disc 1) (![0, 2] i) =
      pushComponent₂ c hc d.dropFirst.base d.dropFirst.fixes (d.dropFirst.disc 0) i by
      fin_cases i <;> exact Category.id_comp _))

theorem unitSecondHom_comp_pushHomTwo (d : PushData 2) :
    unitSecondHom S ≫ pushHomTwo c hc d = pushHomOne c hc d.dropSecond :=
  Subtype.ext (funext fun i => congrArg
    (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ : Fam.Component (withDisk S) (single S) i))
    (show unitSecondComponent S i ≫
        pushComponent₃ c hc d.base d.fixes (d.disc 0) (d.disc 1) (![0, 1] i) =
      pushComponent₂ c hc d.dropSecond.base d.dropSecond.fixes (d.dropSecond.disc 0) i by
      fin_cases i <;> exact Category.id_comp _))

theorem halfBesideHom_comp_attachHom (a : IncreasingMap) (t : I) :
    halfBesideHom S a t ≫ attachHom c hc = pushHomOne c hc (PushData.halfMix a t) :=
  Subtype.ext (funext fun i => congrArg
    (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ : Fam.Component (withDisk S) (single S) i))
    (show halfBesideComponent S a t i ≫
        pushComponent₂ c hc squeeze fixesNonpos_squeeze beyond i =
      pushComponent₂ c hc (PushData.halfMix a t).base (PushData.halfMix a t).fixes
        ((PushData.halfMix a t).disc 0) i by
      fin_cases i
      · exact Category.id_comp _
      · exact (Category.assoc _ _ _).symm))

theorem squeezeBesideHom_comp_attachHom (t : I) :
    squeezeBesideHom c hc t ≫ attachHom c hc =
      pushHomOne c hc (PushData.squeezeThenAttach t) :=
  Subtype.ext (funext fun i => congrArg
    (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ : Fam.Component (withDisk S) (single S) i))
    (show squeezeBesideComponent c hc t i ≫
        pushComponent₂ c hc squeeze fixesNonpos_squeeze beyond i =
      pushComponent₂ c hc (PushData.squeezeThenAttach t).base (PushData.squeezeThenAttach t).fixes
        ((PushData.squeezeThenAttach t).disc 0) i by
      fin_cases i
      · exact Surface.push_comp c hc _ squeeze (fixesNonpos_id.mix fixesNonpos_squeeze t)
          fixesNonpos_squeeze
      · exact Category.id_comp _))

theorem attachHom_comp_attachUnitPath (t : I) :
    attachHom c hc ≫ attachUnitPath c hc t = pushHomOne c hc (PushData.attachThenSqueeze t) :=
  Subtype.ext (funext fun i => congrArg
    (fun m => (Sum.inr ⟨(0 : Fin 1), m⟩ : Fam.Component (withDisk S) (single S) i))
    (show pushComponent₂ c hc squeeze fixesNonpos_squeeze beyond i ≫
        Surface.push c hc (mix t IncreasingMap.id squeeze)
          (fixesNonpos_id.mix fixesNonpos_squeeze t) =
      pushComponent₂ c hc (PushData.attachThenSqueeze t).base (PushData.attachThenSqueeze t).fixes
        ((PushData.attachThenSqueeze t).disc 0) i by
      fin_cases i
      · exact Surface.push_comp c hc squeeze _ fixesNonpos_squeeze
          (fixesNonpos_id.mix fixesNonpos_squeeze t)
      · exact (Category.assoc _ _ _).trans ((congrArg (planeProd beyond IncreasingMap.id ≫ ·)
          (Surface.comp_push c hc _ (fixesNonpos_id.mix fixesNonpos_squeeze t))).trans
            (Category.assoc _ _ _).symm)))

end FactorizationHomology.Bridge

end
