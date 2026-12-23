/-
The abstract cobordisms that underlie combinations of embedded cobordisms.
-/
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap
import Canon.Lemmas.BarNatan.DiskCob3l.Forget
import Canon.Lemmas.BarNatan.LoopIso

/-!
# Underlying combinations of abstract cobordisms

A combination of cobordisms embedded in the cylinder has an underlying combination of abstract
cobordisms, between any two types of its ends.

## Main definitions

* `BarNatan.DiskCob3l.underlying hS hS' f`: the combination that underlies `f`.

## Main results

* `BarNatan.DiskCob3l.underlying_homMk`: its value on a cobordism.
* `BarNatan.DiskCob3.underlying_eq_ofLabel`: the abstract cobordism that underlies a disc.
* `BarNatan.DiskCob3l.underlying_eqToHom`, `BarNatan.DiskCob3l.underlying_traceIso_hom`: two types
  of one smoothing, and the types of isotopic smoothings, are matched by product cobordisms.
-/

open CategoryTheory Set AlgebraicTopology

noncomputable section

namespace BarNatan

/-- A surface between renamed types of its ends. -/
theorem Reading.IsUnderlying.transport {k : ℕ} {b : Fin k → ℂ} {C : Set (ℂ × ℝ)}
    {O O' O₁ O₁' : Smoothing k} {c : O.Loop → Set ℂ} {c' : O'.Loop → Set ℂ} {c₁ : O₁.Loop → Set ℂ}
    {c₁' : O₁'.Loop → Set ℂ} {X : Cobordism O O'} (h : IsUnderlying b c c' C X) (a : O.Iso O₁)
    (a' : O'.Iso O₁') (ha : ∀ l, c₁ (a.loop l) = c l) (ha' : ∀ l, c₁' (a'.loop l) = c' l) :
    IsUnderlying b c₁ c₁' C (X.transport a a') := by
  have he : ∀ x, edge b c c' ((portEquiv a a').symm x) = edge b c₁ c₁' x := by
    rintro (i | l | l)
    · rfl
    · exact congrArg (· ×ˢ {1}) ((ha _).symm.trans (congrArg c₁ (a.loop.apply_symm_apply l)))
    · exact congrArg (· ×ˢ {0}) ((ha' _).symm.trans (congrArg c₁' (a'.loop.apply_symm_apply l)))
  refine ⟨fun x y => ?_, fun x => ?_, h.count_closed⟩
  · rw [Cobordism.transport_rel, h.rel_iff, he, he]
  · rw [← he, h.euler_eq, Cobordism.transport_cls, circleCount_map, Cobordism.transport_genus]

/-- **The abstract cobordism that underlies a disc** is connected and has genus `0`. -/
theorem DiskCob3.underlying_eq_ofLabel {k : ℕ} {S S' : DiskCob3 (circlePoints k)}
    {O O' : BarNatan.Smoothing k} {c : O.Loop → Set ℂ} {c' : O'.Loop → Set ℂ} {C : Set (ℂ × ℝ)}
    (hS : S.IsReading O c) (hS' : S'.IsReading O' c') (hC : IsCobordism S S' C)
    [ContractibleSpace C] (x : Port O O') :
    underlying hS hS' hC = Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) fun _ => rfl := by
  have hX := isUnderlying_underlying hS hS' hC
  have h1 : IsPreconnected C := (isConnected_iff_connectedSpace.2 inferInstance).isPreconnected
  have h2 : ∀ P ∈ FurtherNotions.pieces C, P = C := by
    rintro _ ⟨p, hp, rfl⟩
    exact h1.connectedComponentIn hp
  have h3 := fun y => h2 _ (Reading.component_edge_mem_pieces hS hS' hC.isSurface y)
  refine Cobordism.ext' (fun y z => ?_) (fun y => ?_) (Multiset.ext.2 fun g => ?_)
  · exact iff_of_true ((hX.rel_iff y z).2 ((h3 y).trans (h3 z).symm)) rfl
  · have h4 := hX.euler_eq y
    rw [h3, Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace] at h4
    change _ = 0
    omega
  · refine (hX.count_closed g).trans ((congrArg ncard (eq_empty_of_forall_notMem ?_)).trans
      ((ncard_empty _).trans (Multiset.count_zero g).symm))
    rintro P ⟨hP, -⟩
    exact Reading.not_component_edge_subset hS hS' hC.isSurface x
      ((h3 x).trans (h2 P hP.1).symm ▸ hP.2)

namespace DiskCob3l

open DiskCob3 (IsCobordism Carries isUnderlying_underlying isCobordism_curtain)

variable {k : ℕ} {S S' S'' : DiskCob3 (circlePoints k)} {O O' O'' : Smoothing k}
  {c : O.Loop → Set ℂ} {c' : O'.Loop → Set ℂ} {c'' : O''.Loop → Set ℂ}
  (hS : S.IsReading O c) (hS' : S'.IsReading O' c') (hS'' : S''.IsReading O'' c'')

/-- The combination of abstract cobordisms that underlies a combination of embedded cobordisms,
between two types of its ends. -/
def underlying : ((proj (circlePoints k)).obj S ⟶ (proj (circlePoints k)).obj S') →+
    (Cob3l.of O ⟶ Cob3l.of O') :=
  (Preadditive.leftComp _ (forgetObjIso hS).inv).comp
    ((Preadditive.rightComp _ (forgetObjIso hS').hom).comp (forget k).mapAddHom)

theorem underlying_apply (f : (proj (circlePoints k)).obj S ⟶ (proj (circlePoints k)).obj S') :
    underlying hS hS' f = (forgetObjIso hS).inv ≫ (forget k).map f ≫ (forgetObjIso hS').hom :=
  rfl

/-- **The abstract cobordism that underlies an embedded cobordism.** -/
theorem underlying_homMk {C : Set (ℂ × ℝ)} (hC : IsCobordism S S' C) :
    underlying hS hS' (homMk C hC) = Cob3l.homMk (DiskCob3.underlying hS hS' hC) := by
  rw [underlying_apply, Iso.inv_comp_eq, forget_map_comp_forgetObjIso_hom]

theorem underlying_comp (f : (proj (circlePoints k)).obj S ⟶ (proj (circlePoints k)).obj S')
    (g : (proj (circlePoints k)).obj S' ⟶ (proj (circlePoints k)).obj S'') :
    underlying hS hS'' (f ≫ g) = underlying hS hS' f ≫ underlying hS' hS'' g := by
  simp [underlying_apply]

@[simp]
theorem underlying_id : underlying hS hS (𝟙 _) = 𝟙 _ := by
  rw [underlying_apply, (forget k).map_id, Category.id_comp, Iso.inv_hom_id]

/-- Two types of one smoothing are matched by the product cobordism between equal curves. -/
theorem underlying_eqToHom {S₁ : DiskCob3 (circlePoints k)} {O₁ : Smoothing k}
    {c₁ : O₁.Loop → Set ℂ} (hS₁ : S₁.IsReading O₁ c₁) (e : S = S₁) (a : O.Iso O₁)
    (ha : ∀ l, c₁ (a.loop l) = c l) :
    underlying hS hS₁ (eqToHom (congrArg (proj (circlePoints k)).obj e)) =
      Cob3l.homMk (Cobordism.ofIso a) := by
  subst e
  refine (underlying_homMk hS hS₁ (isCobordism_curtain S)).trans (congrArg Cob3l.homMk ?_)
  exact (isUnderlying_underlying hS hS₁ _).unique ((Reading.isUnderlying_curtain hS
    (isCobordism_curtain S).isSurface).transport (.refl O) a (fun _ => rfl) ha)

/-- The curtain that an isotopy of the disc draws from a smoothing to another one is the product
cobordism, the closed curves being named along the isotopy. -/
theorem underlying_traceIso_hom {g : ℂ ≃ₜ ℂ} (h : Carries g S S') {c' : O.Loop → Set ℂ}
    (hS' : S'.IsReading O c') (hc : ∀ l, g '' c l = c' l) :
    underlying hS hS' ((proj (circlePoints k)).map (DiskCob3.traceIso h).hom) = 𝟙 _ := by
  have hG := DiskCob3.isTrack_track DiskCob3.IsInner.refl h.isInner
  refine (congrArg (underlying hS hS') (congrArg (proj _).map
    (hG.move_homMk (Carries.refl S) h (isCobordism_curtain S)))).trans
      ((underlying_homMk hS hS' _).trans (congrArg Cob3l.homMk (?_ : _ = Cobordism.id O)))
  have hC := isCobordism_curtain S
  refine (isUnderlying_underlying hS hS' _).unique ((Reading.isUnderlying_curtain hS
    hC.isSurface).image_of_edge hS hS hC.isSurface hS hS'
      (hG.isCobordism (Carries.refl S) h hC).isSurface (fun x => ?_) fun p => ?_)
  · obtain ⟨⟨ε, hε, h1⟩, ⟨ε', hε', h2⟩, r, hr, h3⟩ := hG
    rcases x with i | l | l
    · have e := DiskCob3.norm_boundaryPoint i
      exact ⟨(_, 0), ⟨rfl, by simp⟩, (h3 _ 0 (hr.trans_eq e.symm)).symm ▸ ⟨rfl, by simp⟩⟩
    · obtain ⟨z, hz⟩ := FurtherNotions.nonempty_of_mem_pieces (hS.loop_mem l).1
      exact ⟨(z, 1), ⟨hz, rfl⟩, (h1 z 1 (by linarith)).symm ▸ ⟨hz, rfl⟩⟩
    · obtain ⟨z, hz⟩ := FurtherNotions.nonempty_of_mem_pieces (hS.loop_mem l).1
      exact ⟨(z, 0), ⟨hz, rfl⟩, (h2 z 0 hε').symm ▸ ⟨hc l ▸ mem_image_of_mem g hz, rfl⟩⟩
  · rw [← DiskCob3.interior_solidCylinder]
    exact hG.mem_openCylinder_iff p

end DiskCob3l

end BarNatan
